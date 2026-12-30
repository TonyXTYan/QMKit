// Seven quantum revolutions in 30 seconds, as one TeXCast component: `time` is the second of the film, and the deck moves it. The numbers are QMKit's, from physics.js.
// What only joins one scene to the next, and is no physics, is marked JOIN.

import { phaseColour } from "../../../demos/kit/colour.js";
import { startAt, Pace, QUALITIES } from "./pace.js";
import * as physics from "./physics.js";
import { CAT, inWorld } from "./places.js";
import { Newest, looksOf, make } from "./ready.js";
import { attended, sandbox } from "./sandbox.js";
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

/** What the sandbox can change. With these values it is the film. */
export const OWN = {
  separation: 8, wavelength: 1.9, // 1: of the slits and of the wave, in the lab's units
  levels: 24, clock: 0, // 2: the highest n in the sum, and the femtoseconds since the atom's clock was let go
  looks: physics.LOOKS, // 3
  pairs: 100, turned: 0, // 4: the quality of the pairs in percent, and the degrees by which one side's directions are out
  quanta: 45, mass: 0.7, // 5: how many particles each ripple holds on average, and their mass
  twist: 1, // 6: the share of the angles by which the phases are turned
  quality: 100, line: "whole", // 7: of the pairs that carry the cat, in percent, and whether the bits get through
  zoom: 1,
};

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
  [24.4, 0, PI / 2, 32, 0, 0, 0, 0.2, 0.2], // from straight above, so that both sides stay level to the end
  [27.3, 0, PI / 2, 32, 0, 0, 0, 0.2, 0.15],
  [28.4, 0, PI / 2, 33, 0, 0, 0, 0.28, 0],
  [30.0, 0, PI / 2, 33, 0, 0, 0, 0.28, 0],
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

function ring(c, [x, y], r, alpha) {
  c.beginPath();
  c.arc(x, y, r, 0, 2 * PI);
  c.lineWidth = 0.22;
  c.strokeStyle = white(alpha);
  c.stroke();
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
/** In a live deck a scene waits for what is being worked out in the background, and is empty until then. A film or a PDF works it out on the spot. */
const waits = (scene, name) => scene.keep.live && !known.has(name);
/** The same for what the sandbox can change: the film's own, which stays, and the latest other one. What takes long waits, in a live deck, until the slider rests. */
const other = new Map();
export function changed(name, own, key, make, scene = null, later = make) {
  const has = other.get(name);
  if (own || has?.key === key) {
    scene?.keep.drop?.(name); // what was asked for on the way here is not wanted any more
    return own ? once(name, make) : has.it;
  }
  if (scene?.keep.later) {
    scene.keep.later(name, key, later, (it) => other.set(name, { key, it }));
    return has?.it ?? known.get(name) ?? once(name, make);
  }
  other.set(name, { key, it: make() });
  return other.get(name).it;
}
const colourOf = (re, im) => phaseColour(re, im).map((v) => (v <= 0.0031308 ? 12.92 * v : 1.055 * min(v, 1) ** (1 / 2.4) - 0.055));

// --- 1. wave and particle -------------------------------------------------------------------------------------------------------------------------
const HALF = 0.5; // the world to a unit of the lab
const SCREEN_X = 9;
const TALL = 5.6;
const dotPlace = ({ y, up }) => [SCREEN_X, HALF * y, 0.12 + (TALL - 0.24) * up];
function slits(t, scene) {
  if (t > 5.4 || waits(scene, "slits")) return;
  const { separation, wavelength } = scene.own;
  const run = changed("slits", separation === OWN.separation && wavelength === OWN.wavelength, `${separation} ${wavelength}`, () => new physics.Slits({ separation, wavelength }).fly(), scene, () => make("slits", { separation, wavelength }));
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
const NUCLEUS = inWorld([0, 0.32, 0.22]);
/** How many levels are in the sum. It starts with the lowest alone, and each next one comes a little sooner. */
const COUNT = [4.95, 7.25];
export const levelsAt = (t) => (t < COUNT[0] ? clamp((t - 4.8) / 0.15) : 1 + 23 * clamp((t - COUNT[0]) / (COUNT[1] - COUNT[0])) ** 1.7);
/**
 * How much larger the atom is drawn than in the end. A state of level n reaches about 2n² Bohr radii, from 2 to 1,152, so the picture starts close to the nucleus and draws back
 * as the levels come. It does so until all of the cat has room.
 */
const closer = (n) => {
  const m = max(n, 1) + 0.25;
  return n >= 23.999 ? 1 : (1 + (168 / (1.9 * m * m + 1.6 * m)) ** 4) ** 0.25; // 168 Bohr radii have room round the nucleus
};
/** The box round the nucleus that is worked out while the atom is drawn larger by `by`, in the cat's lengths: where it stands, and what is in it. */
const HEART = [0, 0.32, 0.22];
function boxAt(by) {
  if (by === 1) return [physics.BOX, physics.BOX];
  const s = ease(1 / by, 0.25, 1);
  const from = physics.BOX.from.map((v, d) => mix(HEART[d] - 0.8, v, s));
  const size = physics.BOX.size.map((v) => mix(1.6, v, s));
  return [{ from, size }, { from: from.map((v, d) => HEART[d] + (v - HEART[d]) / by), size: size.map((v) => v / by) }];
}
/** When the first atoms are looked at, one by one. After that many are, faster and faster. */
const FIRST = [8.15, 8.6, 8.95, 9.2, 9.4];
const looksAt = (t) => (t < FIRST.at(-1) ? FIRST.filter((it) => t >= it).length : round(FIRST.length * (physics.LOOKS / FIRST.length) ** clamp((t - FIRST.at(-1)) / 0.95)));
const atom = () => once("atom", () => new physics.HydrogenCat());
const FEMTO = 41.3414; // atomic units of time to a femtosecond
const NM = CAT / (400 * 0.0529177); // the world to a nanometre, once the cat has its own size
function cloud(t, scene) {
  if (t < 4.7 || t > 10.7 || waits(scene, "atom")) return;
  const it = atom();
  const { own } = scene;
  const upTo = min(levelsAt(t), own.levels);
  const by = closer(upTo);
  const time = own.clock * FEMTO;
  const [box, inside] = boxAt(by);
  const [a, b] = [inWorld(box.from), inWorld(box.from.map((v, d) => v + box.size[d]))];
  // Each look ends the cloud of one atom. The next atom is made in the same state.
  let light = ease(t, 4.8, 4.95);
  const last = FIRST.findLast((when) => t >= when);
  if (last) light = ease(t, last + 0.12, last + 0.3) * (1 - ease(t, 9.5, 10.15));
  scene.cloud = { atom: it, mixture: it.mixture(upTo, time), box: inside, upTo, t: time, key: `${upTo} ${time}`, low: [a[0], b[1], a[2]], high: [b[0], a[1], b[2]], light };
  const counted = there(t, 4.8, 4.95, 7.75, 8);
  scene.flat[`n${clamp(floor(upTo + 1e-9), 1, 24)}`] = [108, 34, counted];
  // The length that the line under it stands for: it grows shorter as the picture draws back, and then the next one takes over
  const here = there(t, 4.8, 4.95, 7.75, 8);
  const [x, y] = [109, 41];
  scene.paint.push((c, stage) => {
    const wide = hypot(...[0, 1].map((d) => stage.at(...inWorld([1, 0.32, 0.22]))[d] - stage.at(...inWorld([0, 0.32, 0.22]))[d])) / CAT; // the slide's millimetres to a unit of the world
    for (const [name, long] of LENGTHS) {
      const w = long * NM * by * wide;
      const seen = here * ease(w, 3.2, 4.6) * (1 - ease(w, 34, 46));
      scene.flat[name] = [x + w + 2, y, seen];
      line(c, [[x, y - 0.9], [x, y], [x + w, y], [x + w, y - 0.9]], 0.3, 0.8 * seen);
    }
  });
}
const LENGTHS = [["tenth", 0.1], ["one_nm", 1], ["ten", 10]];
const DEPTHS = 1 << 16;
/** Puts the dots in order from the back to the front, so that the near ones hide the far ones. The depths are whole numbers up to 65,535, so this takes two passes and no comparisons. */
function sorted(count, depth, keep) {
  const { order, level, sums } = (keep.sorting ??= { order: new Uint32Array(physics.LOOKS), level: new Uint16Array(physics.LOOKS), sums: new Uint32Array(DEPTHS + 1) });
  let [near, far] = [Infinity, -Infinity];
  for (let i = 0; i < count; i++) {
    near = min(near, depth[i]);
    far = max(far, depth[i]);
  }
  sums.fill(0);
  const by = (DEPTHS - 1) / (far - near || 1);
  for (let i = 0; i < count; i++) {
    level[i] = (far - depth[i]) * by;
    sums[level[i] + 1]++;
  }
  for (let k = 0; k < DEPTHS; k++) sums[k + 1] += sums[k];
  for (let i = 0; i < count; i++) order[sums[level[i]]++] = i;
  return order;
}
function looks(t, scene) {
  if (t < FIRST[0] || t > 12.3 || waits(scene, "atom")) return;
  const it = atom();
  const dots = (it.dots ??= looksOf(it));
  const { keep } = scene;
  const many = min(looksAt(t), scene.own.looks);
  const out = 1 - ease(t, 11.85, 12.2);
  const { yaw, pitch } = scene.look;
  const [ax, ay, az] = [-sin(yaw) * cos(pitch), cos(yaw) * cos(pitch), -sin(pitch)]; // away from the eye, as camera() in demos/kit/surface.js has it
  const crowd = ease(log10(max(many, 1)), 1.5, 3.7);
  const large = mix(2, 0.56, crowd);
  const { place, ink, depth, data } = (keep.dots ??= { place: new Float32Array(4 * physics.LOOKS), ink: new Float32Array(physics.LOOKS), depth: new Float32Array(physics.LOOKS), data: new Float32Array(8 * physics.LOOKS) });
  const gather = t > 10.95;
  for (let i = 0, q = 0; i < many; i++, q += 4) {
    const s = gather ? ease(t, 10.95 + 0.000005 * i, 11.8 + 0.000005 * i) : 0; // JOIN: the dots run together into the source of the next scene
    const x = dots[q] * (1 - s);
    const y = dots[q + 1] * (1 - s);
    const z = dots[q + 2] * (1 - s);
    place[q] = x;
    place[q + 1] = y;
    place[q + 2] = z;
    place[q + 3] = s;
    ink[i] = mix(1, dots[q + 3], crowd * (1 - s));
    depth[i] = ax * x + ay * y + az * z;
  }
  const order = sorted(many, depth, keep);
  for (let k = 0, o = 0; k < many; k++, o += 8) {
    const i = order[k];
    const s = place[4 * i + 3];
    data[o] = place[4 * i];
    data[o + 1] = place[4 * i + 1];
    data[o + 2] = place[4 * i + 2];
    data[o + 3] = mix(large, 0.4, s);
    data[o + 4] = data[o + 5] = data[o + 6] = ink[i];
    data[o + 7] = out * mix(1, 0.25, s);
  }
  scene.dots = { data, count: many };
  for (const [i, when] of FIRST.entries()) {
    const flash = t < when ? 0 : exp(-(t - when) / 0.13);
    if (flash > 0.02 && i < many) scene.points.push([...dots.subarray(4 * i, 4 * i + 3), 9 * sqrt(flash), 1, 1, 1, 0.8 * flash]);
  }
  // The words say how many there are only where that is true
  const asked = scene.own.looks;
  scene.flat.one = [108, 36, asked === 1 ? there(t, 8.2, 8.35, 10.9, 11.1) : there(t, 8.2, 8.35, 9.3, 9.5)];
  scene.flat.looks = [108, 36, asked === physics.LOOKS ? there(t, 10.2, 10.4, 10.9, 11.1) : 0];
}

// --- 4. entanglement --------------------------------------------------------------------------------------------------------------------------------------
const CHART = { left: 34, right: 126, top: 35, bottom: 69, from: 100, to: 10000, low: 1.4, high: 3.8 };
function entangled(t, scene) {
  if (t < 11.4 || t > 16.4) return;
  const { pairs, turned } = scene.own;
  const run = changed("bell", pairs === OWN.pairs && !turned, `${pairs} ${turned}`, () => physics.bellTest({ quality: pairs / 100, turn: turned }));
  const on = there(t, 11.7, 12.1, 15.15, 15.5);
  const chart = there(t, 12, 12.35, 15, 15.3);
  const { left, right, top, bottom, from, to, high } = CHART;
  const low = min(CHART.low, ...run.history.filter(([n]) => n >= from).map(([, S]) => S - 0.3)); // the sandbox can bring S down to −2√2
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
    const floorOf = y(max(low, -run.local)); // local answers keep S between −2 and 2
    c.fillRect(left, y(run.local), right - left, floorOf - y(run.local));
    if (low < -run.local) line(c, [[left, floorOf], [right, floorOf]], 0.4, 0.95 * chart);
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
  // The band's name, in the middle of what the curve leaves free of it: above the curve or below it
  const [roof, base] = [run.local, max(low, -run.local)];
  const S = clamp(run.S, base, roof);
  scene.flat.region = [(left + right) / 2, y(roof - S > S - base ? (roof + S) / 2 : (S + base) / 2), 0.9 * chart];
}

// --- 5. fields, and 6. what a phase of its own at each place asks for ------------------------------------------------------------------------------------------
const METRE = 1.55; // the world to a metre of the Symmetry lab's bowl
const electronTime = (t) => max((t - 18.5) * 3.1, 0);
const twistAt = (t) => ease(t, 19.15, 20.05);
function fields(t, scene) {
  if (t < 15.2 || t > 21.6 || (t > 18.25 && waits(scene, "electron"))) return;
  const { quanta, mass, twist } = scene.own;
  const field = changed("field", quanta === OWN.quanta && mass === OWN.mass, `${quanta} ${mass}`, () => new physics.Field({ quanta, mass }));
  const { n: [nx, ny], size: [wide, deep] } = field;
  const own = ease(t, 18.25, 18.95); // JOIN: the ripples settle, and one electron's wave rises
  const now = field.at((t - 15.45) * 5);
  const made = ease(t, 15.45, 15.95); // the ripples are switched on. From then on nothing is done to them
  const calm = 1 - own;
  const electron = own > 0 ? once("electron", () => new physics.Electron()) : null;
  const psi = electron?.at(electronTime(t), twist * twistAt(t));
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
// The two squares of the last scene, and between them the wires
const SQUARE = { x: 10.9, y: 0.8, side: 10.4 };
const [WIRE0, WIRE1] = [-5.35, 5.35];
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
  if (t < 19 || t >= WIRED || waits(scene, "electron")) return;
  const electron = once("electron", () => new physics.Electron());
  const list = once("arrows", () => electron.arrows(4).filter(([, , a, b]) => hypot(a, b) > 0.12).sort((p, q) => p[0] - q[0]));
  const grow = scene.own.twist * twistAt(t);
  const gather = ease(t, 20.45, 21.25);
  const wave = (t - 20.4) * 0.55;
  scene.paint.push((c, stage) => {
    const at = (x, y, z = 0) => stage.at(x, y, z);
    // A = ∇χ, the field that the turned phases ask for. JOIN: it then runs together into a ripple of itself, which is what a photon is.
    const seen = min(abs(grow), 1) * (1 - ease(t, 21.2, 21.6));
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

// --- 7. quantum information ------------------------------------------------------------------------------------------------------------------------------------------
/** When the cat sets out on each trip, and when it has arrived. After the last one it goes on at the same pace, if anyone lets it: the film ends before that. */
const TRIPS = [[24.55, 25.95], [26.05, 27.25], [27.5, 28.7], [28.75, 29.9]];
const PACE = 1.3;
const tripAt = (t) => {
  const k = TRIPS.findLastIndex(([from]) => t >= from);
  if (k < 0) return [0, 0];
  if (k < TRIPS.length - 1 || t < 30) return [k, clamp((t - TRIPS[k][0]) / (TRIPS[k][1] - TRIPS[k][0]))];
  const more = floor((t - 30) / PACE);
  return [TRIPS.length + more, clamp((t - 30 - more * PACE) / (0.92 * PACE))];
};
/** On a trip, from 0 to 1: when the k-th qubit is measured, and when its two bits have come and it is put right. */
const measuredAt = (k) => 0.06 + 0.032 * k;
const toldAt = (k) => measuredAt(k) + 0.46;
function information(t, scene) {
  if (t < 23.6) return;
  const { quality, line: wire } = scene.own;
  const run = once("trips", () => new physics.Trips());
  const { qubits, side, order } = run;
  const [trip, u] = tripAt(t);
  const cut = wire === "cut";
  const count = (when) => order.filter((q, k) => u >= when(k)).length;
  const { from, to } = run.trip(trip, count(measuredAt), cut ? 0 : count(toldAt), { quality: quality / 100, cut });
  const way = trip % 2 ? -1 : 1; // the even trips go to the right
  const calm = mix(1, 0.45, ease(t, 27.3, 28.2)); // the lines step back for the name
  const next = u >= 1 ? 1 : ease(u, 0, 0.05); // fresh pairs, for each trip its own
  scene.paint.push((c, stage) => {
    const at = (x, y) => stage.at(x, y);
    order.forEach((q, k) => {
      const y = wireAt(q);
      const joined = q > 1 && q < 10; // these eight were gluon lines
      if (joined && t < WIRED) return;
      // A pair, until it is used up. Then the two bits, on their way
      const whole = ease(t, 23.8, 24.3);
      const reach = joined ? 1 : whole;
      const gone = ease(u, measuredAt(k), measuredAt(k) + 0.05);
      const pair = (trip || joined ? 1 : whole) * (trip ? next : 1) * (1 - gone);
      const strength = mix(0.32, 0.9, quality / 100);
      if (pair > 0) line(c, [at(mix(0, WIRE0, reach), y), at(mix(0, WIRE1, reach), y)], mix(0.4, 0.3, ease(t, WIRED, 24.55)), mix(joined ? 1 : 0.4, 0.4, ease(t, WIRED, 24.55)) * strength * pair * calm);
      line(c, [at(WIRE0, y), at(WIRE1, y)], 0.16, 0.1 * whole * calm);
      const go = (u - measuredAt(k)) / (toldAt(k) - measuredAt(k));
      const far = cut ? 0.5 : 1;
      if (go > 0 && go < far) {
        const x = mix(way * WIRE0, way * WIRE1, go);
        const seen = 0.8 * calm * (cut ? 1 - ease(go, 0.35, 0.5) : 1);
        for (const [i, bit] of [answer(run, trip, q) >> 1, answer(run, trip, q) & 1].entries()) { // a full dot is a 1, a ring a 0
          const p = at(x - 0.4 * way * i, y);
          if (bit) disc(c, p, 0.5, seen);
          else ring(c, p, 0.42, seen);
        }
      }
    });
  });
  // The two registers, a square for each of their 4,096 pixels, as bright as its chance. What has a phase has a colour, the rest is grey
  const shown = ease(t, 23.95, 24.45);
  const cell = SQUARE.side / side;
  const rise = 0.5 * clamp((PI / 2 - scene.look.pitch) / 0.4); // flat from straight above, and columns once someone turns it
  scene.tiles = rise < 1e-9;
  if (shown > 0) for (const [state, x] of [[from, -way * SQUARE.x], [to, way * SQUARE.x]]) {
    const [x0, y0] = [x - SQUARE.side / 2, SQUARE.y + SQUARE.side / 2];
    for (let i = 0; i < side * side; i++) {
      const p = side * side * state.p[i]; // 1 if all were alike
      const light = shown * min(p / 2.8, 1.1);
      if (light < 0.02) continue;
      const root = sqrt(state.p[i]) || 1;
      scene.boxes.push([x0 + ((i % side) + 0.5) * cell, y0 - (floor(i / side) + 0.5) * cell, 0.506 * cell, 0.506 * cell, 0.01 + rise * min(sqrt(p), 1.8), state.re[i] / root, state.im[i] / root, light]);
    }
  }
  const named = there(t, 24.3, 24.6, 27.1, 27.4);
  scene.anchors.many = [-SQUARE.x, SQUARE.y + SQUARE.side / 2 + 0.6, 0, named];
  scene.anchors.costs = [0, wireAt(11) - 0.75, 0, named];
  scene.flat.url = [WIDE / 2, 77, ease(t, 28.65, 29.1)];
}
const answer = (run, trip, q) => run.bits(trip)[q];

// --- all of it ----------------------------------------------------------------------------------------------------------------------------------------------------------
const SCENES = [slits, cloud, looks, entangled, fields, forces, information];
/** The points that the deck puts its labels on. One that is not there yet is not seen. */
const LABELS = [...Array.from({ length: 24 }, (_, i) => `n${i + 1}`), ..."tenth one_nm ten one looks local quantum region field e1 e2 m1 m2 photon u1 su2 su3 many costs url".split(" ")];
/** What there is to draw at a second of the film. `own` is what the sandbox has set, and `turn` by how much someone turned the camera: yaw and pitch. */
export function sceneAt(t, keep = {}, own = OWN, turn = [0, 0]) {
  const { look, floor: ground } = lookAt(t);
  Object.assign(look, { yaw: look.yaw + turn[0], pitch: clamp(look.pitch + turn[1], min(look.pitch, 0.02), max(look.pitch, 1.55)), distance: look.distance / own.zoom });
  const scene = { keep, own, points: [], dots: null, boxes: [], tiles: false, glass: [], paint: [], anchors: {}, flat: {}, sheet: null, cloud: null, look, floor: ground };
  for (const name of LABELS) scene.anchors[name] = [0, 0, 0, 0];
  for (const part of SCENES) part(t, scene);
  for (const name of Object.keys(scene.flat)) delete scene.anchors[name];
  return scene;
}

/** What is worked out in the background, in the order in which it is needed. Each is worked out once, however often it is asked for. */
const WORKS = ["slits", "atom", "electron"];
const making = new Map();
const work = (name) => making.get(name) ?? (making.set(name, known.has(name) ? Promise.resolve() : make(name).then((it) => known.has(name) || known.set(name, it))), making.get(name));
const PATIENCE = 12000; // ms. A computer that takes longer to work the scenes out is to show the video
const wait = (ms) => new Promise((done) => setTimeout(done, ms));

export const component = {
  mount(element, given, box) {
    // A deck for people. A film of it, a PDF or a still has no controls
    const live = attended(globalThis.TeXCast?.bar, performance.getEntriesByType?.("navigation")[0]?.name, document.querySelector('link[rel="home"]') !== null);
    let stage = null;
    try {
      stage = new Stage(element);
    } catch (error) {
      if (!live) throw error; // a live deck has the video
    }
    const keep = { live };
    let scene = null;
    let last = given;
    let bar = null; // the sandbox, where the deck is live
    let pace = new Pace();
    const turn = [0, 0]; // by how much someone turned the camera
    let drawn = 0; // when, and whether that was a finer picture than usual, of a film that stands
    let fine = false;
    let more = 0; // seconds since the end, in which the cat goes on
    const draw = (values) => {
      if (!stage || bar?.watching()) return;
      if (fine) [fine, stage.quality] = [false, pace.quality];
      const own = { ...OWN };
      for (const [name, v] of Object.entries(values)) if (name in OWN) own[name] = typeof OWN[name] === "number" ? Number(v) : String(v);
      const t = clamp(Number(values.time) || 0, 0, TIMES.at(-1));
      scene = sceneAt(t < TIMES.at(-1) ? t : t + more, keep, own, turn);
      drawn = performance.now();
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
    /** How many ms the slowest scenes take to be worked out and drawn, at one quality: the quickest of three goes at each, but one go is enough where it is far too slow. */
    const cost = async (level, times = [2, 7, 9.7, 25.5]) => {
      stage.quality = QUALITIES[level];
      let most = 0;
      for (const at of times) {
        let least = Infinity;
        for (let i = 0; i < 3 && least > 10; i++) {
          const from = performance.now();
          draw({ ...given, time: at + 0.02 * i });
          stage.finish();
          least = min(least, performance.now() - from);
          await wait(0);
          if (least > 150) return least;
        }
        most = max(most, least);
      }
      return most;
    };
    /** Draws a few pictures out of sight, to find what this computer can do. Gives back whether it can play the film. */
    const trial = async () => {
      const coarsest = QUALITIES.length - 1;
      element.style.visibility = "hidden";
      stage.onCard = true;
      for (const at of [2, 7, 9.7, 25.5]) await cost(coarsest, [at]); // at first the card gets its programs, which is no measure
      const card = await cost(0, [7]);
      if (stage.onCard && card > 12) { // is the processor quicker at the atom's sums? Where there is no real graphics card, it is
        stage.onCard = false;
        stage.onCard = card <= (await cost(0, [7]));
      }
      const times = QUALITIES.map(() => Infinity);
      times[0] = await cost(0);
      for (let level = times[0] > 150 ? coarsest : 1; level <= coarsest && min(...times) >= 15; level++) times[level] = await cost(level);
      const level = startAt(times);
      pace = new Pace(level ?? coarsest);
      stage.quality = pace.quality;
      element.style.visibility = "";
      return level !== null;
    };
    /** Gets all scenes ready. False means that the video is to play instead. `patient` is for someone who wants it live all the same. */
    const prepare = async (say, patient = false) => {
      if (!stage) return false;
      let done = 0;
      const all = WORKS.length + 2;
      say(done, all);
      const works = Promise.all(WORKS.map((name) => work(name).then(() => (say(++done, all), draw(last)))));
      if (await Promise.race([works.then(() => false), patient ? new Promise(() => {}) : wait(PATIENCE).then(() => true)])) return false;
      await wait(0);
      once("trips", () => new physics.Trips());
      say(++done, all);
      await wait(0);
      const quick = await trial();
      draw(last);
      return quick || patient;
    };
    // In a live deck: the bar, a wait for what takes long, and at the end the cat that goes on
    const newest = new Newest();
    const start = setTimeout(() => {
      const { deck } = globalThis.TeXCast ?? {};
      if (!live || !deck) return;
      keep.later = (name, key, make, put) => newest.ask(name, key, make, (it) => {
        put(it);
        draw(last);
      });
      keep.drop = (name) => newest.drop(name);
      bar = sandbox({ deck, now: () => Number(last.time) || 0, prepare, film: given.film && String(given.film), able: stage !== null });
      let was = performance.now();
      const on = (now) => {
        const ms = now - was;
        was = now;
        ticking = requestAnimationFrame(on);
        if (!stage || bar.watching() || document.hidden) return;
        // A picture that stands has time to look better
        if (!bar.playing() && !fine && pace.level > 0 && bar.ready() && now - drawn > 400 && Number(last.time) < TIMES.at(-1)) {
          stage.quality = QUALITIES[pace.level > 3 ? 2 : 0];
          draw(last);
          fine = true;
        }
        if (bar.held() || matchMedia("(prefers-reduced-motion: reduce)").matches) return;
        const ended = Number(last.time) >= TIMES.at(-1);
        more = ended ? more + min(ms / 1000, 0.1) : 0;
        if (ended) draw(last);
        if ((ended || bar.playing()) && pace.frame(ms)) stage.quality = pace.quality;
      };
      ticking = requestAnimationFrame(on);
    });
    let ticking = 0;
    const seen = new IntersectionObserver((entries) => entries.some((e) => e.isIntersecting) && draw(last));
    seen.observe(element);
    const sized = new ResizeObserver(() => draw(last)); // the sliders came or went, or the window has another size
    if (live) sized.observe(element);
    return {
      update(values) {
        if (!bar?.held() && values.time !== last.time) for (const d of [0, 1]) turn[d] *= 0.9; // the film takes the camera back
        draw((last = values));
      },
      drag({ dx, dy }) {
        turn[0] -= 3 * dx;
        turn[1] += 2 * dy;
        draw(last);
      },
      destroy() {
        clearTimeout(start);
        cancelAnimationFrame(ticking);
        newest.stop();
        bar?.destroy();
        seen.disconnect();
        sized.disconnect();
        stage?.destroy();
      },
      /** Points for LaTeX's own labels, in mm from the lower left corner, and how well each shows. */
      anchors() {
        if (!scene) return {};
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
