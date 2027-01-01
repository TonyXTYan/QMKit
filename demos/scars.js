// Quantum scars: the high states of a stadium, whose classical paths are chaotic, and the ones that nevertheless gather along a path that
// repeats. A packet can be let go along the same paths, and a circle, where nothing is chaotic, is the contrast.
//
// Lengths are in nanometres and the particle is an electron, with ħ = m = 1, as in shapes.js: an energy of 1 is 76.2 meV, and a time of 1 is
// ħ/(76.2 meV) = 8.64 fs. The stadium has caps of radius 3 nm whose centres are 3 nm either side of the middle, so it is 12 nm long and 6 nm across.
// The circle has the same radius. billiard.js finds the states. Both boxes are the same left to right and upside down, so a quarter of each is
// enough to keep, and a state is known everywhere by its class, even or odd each way.

import { CLASSES, gauss, levels, paint } from "./parts/billiard.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, disc, pixels, polyline } from "./kit/draw.js";
import { finer, lay, table as drawTable } from "./kit/field.js";
import { mapOf } from "./kit/maps.js";
import { canvas } from "./kit/pictures.js";
import { MEV } from "./parts/shapes.js";

const { PI, abs, cos, sin, exp, hypot, max, min, round, sqrt } = Math;
export const STATES = 500; // how many states of a box there are to go through, and to make a packet of
export const FROM = 200; // the first level of the hunt: below it a wave is longer than 1 nm, too long to follow a path in a box of this size
const TUBE = 0.3; // nm, half the width of the strip along a path in which a state is weighed
const RADIUS = 3; // nm, of the caps and of the circle
const HALF = 3; // nm, from the middle to the centre of each cap
const STEP = 0.075; // nm, between the points of the grid: eight for the shortest wave
const BLUR = 0.3; // of a wavelength: how far a picture is blurred to lose the ripples and keep where the state is
const FS = 658.2119569 / MEV; // femtoseconds in a time of 1: ħ in meV·fs, over what an energy of 1 is worth
const SHEET = { x0: -6.35, x1: 6.35, y0: -3.35, y1: 3.35 };

// --- the boxes and their paths -----------------------------------------------------------------------------------------------------------
const cap = (x0) => (n) => gauss(n).map(([s, w]) => {
  const [a, b] = [cos((s * PI) / 2), sin((s * PI) / 2)];
  return [x0 + RADIUS * a, RADIUS * b, a, b, (w * RADIUS * PI) / 2];
});
const outline = (x0) => Array.from({ length: 131 }, (_, i) => { // one cap, the other, and back to where it began
  const a = -PI / 2 + (2 * PI * (i > 64 ? i - 1 : i)) / 128;
  return i === 130 ? [x0, -RADIUS] : [(i <= 64 ? x0 : -x0) + RADIUS * cos(a), RADIUS * sin(a)];
});
export const BOXES = {
  stadium: {
    reach: HALF + RADIUS, area: 4 * HALF * RADIUS + PI * RADIUS ** 2, line: outline(HALF),
    wall: (n) => [...gauss(n).map(([s, w]) => [HALF * s, RADIUS, 0, 1, HALF * w]), ...cap(HALF)(n)],
    has: (x, y) => abs(y) < RADIUS && hypot(max(abs(x) - HALF, 0), y) < RADIUS,
  },
  circle: { reach: RADIUS, area: PI * RADIUS ** 2, line: outline(0), wall: cap(0), has: (x, y) => hypot(x, y) < RADIUS },
};
/**
 * The paths that repeat, from the middle of the box and back to it.
 *
 * In the stadium only the bow-tie and the path across are isolated and unstable: a ball a hair off one of them veers away. A state that gathers on such
 * a path is scarred. The bow-tie leaves the middle at 30° and meets the caps 60° round from their tips. Up and down is one of a whole family, one for
 * each place along the straight walls, and none of them is unstable: what gathers there are bouncing-ball modes, a plainer thing.
 *
 * In the circle every path through the middle is a diameter, whichever way it sets out.
 */
const CORNER = [HALF + RADIUS * cos(PI / 3), RADIUS * sin(PI / 3)];
export const PATHS = {
  stadium: {
    bowtie: [[0, 0], CORNER, [CORNER[0], -CORNER[1]], [-CORNER[0], CORNER[1]], [-CORNER[0], -CORNER[1]], [0, 0]],
    horizontal: [[0, 0], [HALF + RADIUS, 0], [-HALF - RADIUS, 0], [0, 0]],
    vertical: [[0, 0], [0, RADIUS], [0, -RADIUS], [0, 0]],
  },
  circle: Object.fromEntries([["bowtie", PI / 6], ["horizontal", 0], ["vertical", PI / 2]].map(([name, a]) => {
    const [x, y] = [RADIUS * cos(a), RADIUS * sin(a)];
    return [name, [[0, 0], [x, y], [-x, -y], [0, 0]]];
  })),
};
/** What it is when a state gathers along a path. */
const kindOf = (shape, orbit) => (shape === "circle" ? "regular" : orbit === "vertical" ? "bouncing-ball" : "scar");
export const long = (path) => path.slice(1).reduce((sum, [x, y], i) => sum + hypot(x - path[i][0], y - path[i][1]), 0);
/** The place on a path this far along it, round and round. */
export function along(path, far) {
  let left = far % long(path);
  for (let i = 1; i < path.length; i++) {
    const [[x, y], [u, v]] = [path[i - 1], path[i]];
    const side = hypot(u - x, v - y);
    if (left <= side || i === path.length - 1) return [x + ((u - x) * left) / side, y + ((v - y) * left) / side];
    left -= side;
  }
}
/** How far a place is from a path. */
function off(path, x, y) {
  let near = Infinity;
  for (let i = 1; i < path.length; i++) {
    const [x1, y1] = path[i - 1];
    const [vx, vy] = [path[i][0] - x1, path[i][1] - y1];
    const s = min(max(((x - x1) * vx + (y - y1) * vy) / (vx * vx + vy * vy), 0), 1);
    near = min(near, hypot(x - x1 - s * vx, y - y1 - s * vy));
  }
  return near;
}
/** How many waves of wavenumber `k` there are in once round a path of the stadium. */
export const waves = (orbit, k) => (k * long(PATHS.stadium[orbit])) / (2 * PI);
/**
 * The number of waves nearest to `n` with which a state of class `of` can build up on a path of the stadium.
 *
 * Half way round, a wave is in the middle again and goes the mirror image of the way it set out: left to right on the bow-tie and across, upside down
 * on the way up and down. A state is its own mirror image or the opposite, so by then the wave must have come to + or - what it was. On the way each
 * bounce turns it over, as at any hard wall, and each bounce off a cap brings it to a focus, which sets it back by a quarter of a wave.
 *   bow-tie       two bounces, two foci    even states have an odd number of waves round the whole path, and odd ones an even number
 *   across        one bounce, one focus    even ones half a wave less than an even number, and odd ones half a wave more
 *   up and down   one bounce, no focus     as for the bow-tie
 */
export function inStep(orbit, of, n) {
  const even = of[orbit === "vertical" ? 1 : 0] === "even";
  const first = orbit === "horizontal" ? (even ? 1.5 : 0.5) : even ? 1 : 0;
  return first + 2 * round((n - first) / 2);
}
/** Whether a state is zero all along a path because of its symmetry alone. */
const never = (orbit, of) => orbit === "horizontal" && of[1] === "odd";

/** The six levels of the hunt that gather most on each path of the stadium, the first the most. The tests work them out again. */
export const STRONGEST = { bowtie: [434, 229, 214, 455, 395, 202], horizontal: [249, 232, 216, 375, 330, 419], vertical: [482, 431, 384, 297, 220, 258] };
const next = (list, level) => list[(list.indexOf(level) + 1) % list.length];

// --- the states ---------------------------------------------------------------------------------------------------------------------------
const places = (n) => Float64Array.from({ length: n }, (_, i) => (i + 0.5) * STEP);
const flip = (parity, on) => (on && parity === "odd" ? -1 : 1);
const SIGNS = [[0, 0], [0, 1], [1, 0], [1, 1]]; // whether a quarter is turned over left to right, and upside down

const ready = new Map(); // what has been worked out for each box: it never changes
/** The states of one box: k and class of each, its values on the quarter grid, and how much of each lies along each path. */
export function boxOf(shape) {
  if (ready.has(shape)) return ready.get(shape);
  const box = BOXES[shape];
  const [x, y] = [places(Math.ceil(box.reach / STEP)), places(Math.ceil(RADIUS / STEP))];
  const inside = new Uint8Array(x.length * y.length);
  x.forEach((u, i) => y.forEach((v, j) => { inside[i * y.length + j] = box.has(u, v) ? 1 : 0; }));
  const states = levels(box, STATES).map((state) => {
    const psi = paint(state, x, y, new Float32Array(inside.length));
    for (let q = 0; q < psi.length; q++) if (!inside[q]) psi[q] = 0;
    return { ...state, psi, kind: CLASSES.indexOf(state.of) };
  });
  // Where the density is looked at, all four quarters of it are the same, so a strip can be folded onto one of them.
  const room = inside.reduce((n, v) => n + v, 0);
  const strips = Object.fromEntries(Object.entries(PATHS[shape]).map(([orbit, path]) => {
    const weight = new Float32Array(inside.length);
    x.forEach((u, i) => y.forEach((v, j) => {
      const q = i * y.length + j;
      if (inside[q]) weight[q] = SIGNS.filter(([a, b]) => off(path, a ? -u : u, b ? -v : v) < TUBE).length / 4;
    }));
    const covers = weight.reduce((n, v) => n + v, 0) / room;
    const shares = Float64Array.from(states, ({ psi }) => {
      let [there, all] = [0, 0];
      for (let q = 0; q < psi.length; q++) {
        there += weight[q] * psi[q] * psi[q];
        all += psi[q] * psi[q];
      }
      return there / all;
    });
    const gathered = shares.map((v) => v / covers);
    const hunted = [...gathered.slice(FROM - 1)].sort((a, b) => a - b);
    return [orbit, { covers, shares, gathered, usual: hunted[hunted.length >> 1], much: hunted[Math.floor(0.95 * hunted.length)], best: hunted.at(-1) }];
  }));
  const it = {
    shape, x, y, inside, states, strips, k: Float64Array.from(states, ({ k }) => k),
    sides: Object.fromEntries(Object.keys(strips).map((orbit) => [orbit, Uint8Array.from(states, ({ of }) => of[orbit === "vertical" ? 1 : 0] === "even")])),
  };
  ready.set(shape, it);
  return it;
}

/**
 * A round Gaussian packet let go in the middle of the box and pushed along a path, as its share of each state. The walls cut its edge off, and
 * it is then made whole again. `caught` is how much of it the states there are hold.
 */
export function packet(box, orbit, width, push) {
  const { x, y, inside, states, shape } = box;
  const [, [ux, uy]] = PATHS[shape][orbit];
  const way = hypot(ux, uy);
  // The part of the packet in each class, over one quarter.
  const parts = CLASSES.map(() => [new Float64Array(inside.length), new Float64Array(inside.length)]);
  let whole = 0;
  x.forEach((u, i) => y.forEach((v, j) => {
    const q = i * y.length + j;
    if (!inside[q]) return;
    const fall = exp(-(u * u + v * v) / (4 * width * width));
    whole += 4 * fall * fall;
    for (const [a, b] of SIGNS) {
      const phase = (push * ((a ? -u : u) * ux + (b ? -v : v) * uy)) / way;
      CLASSES.forEach(([px, py], n) => {
        const sign = flip(px, a) * flip(py, b);
        parts[n][0][q] += sign * fall * cos(phase);
        parts[n][1][q] += sign * fall * sin(phase);
      });
    }
  }));
  const shares = states.map(({ psi, kind }) => {
    const [re, im] = parts[kind];
    let [a, b] = [0, 0];
    for (let q = 0; q < psi.length; q++) {
      a += psi[q] * re[q];
      b += psi[q] * im[q];
    }
    return [(a * STEP) / sqrt(whole), (b * STEP) / sqrt(whole)];
  });
  const caught = shares.reduce((sum, [a, b]) => sum + a * a + b * b, 0);
  const mean = shares.reduce((sum, [a, b], n) => sum + ((a * a + b * b) * states[n].k ** 2) / 2, 0) / caught;
  return { shares, caught, mean };
}

/** A density over the whole grid, blurred by a round Gaussian of width `by` in nm. */
function blurred(density, nx, ny, by) {
  const reach = Math.ceil((3 * by) / STEP);
  const bell = Array.from({ length: 2 * reach + 1 }, (_, i) => exp(-(((i - reach) * STEP) ** 2) / (2 * by * by)));
  const sum = bell.reduce((a, b) => a + b, 0);
  const pass = (from, n, stride, lines, apart) => {
    const to = new Float32Array(from.length);
    for (let l = 0; l < lines; l++) {
      for (let i = 0; i < n; i++) {
        let v = 0;
        for (let d = max(-reach, -i); d <= min(reach, n - 1 - i); d++) v += bell[d + reach] * from[l * apart + (i + d) * stride];
        to[l * apart + i * stride] = v / sum;
      }
    }
    return to;
  };
  return pass(pass(density, ny, 1, nx, ny), nx, ny, ny, 1);
}

export class Scars {
  t = 0; // femtoseconds
  constructor(params) {
    this.params = params;
    this.#make();
  }
  set(params) {
    const was = this.params;
    this.params = params;
    if (["shape", "mode", "orbit", "width", "push"].every((name) => params[name] === was[name])) return true;
    if (params.mode === "packet") return false; // it is let go anew, from the start
    this.#make();
    return true;
  }
  #make() {
    const { shape, orbit, width, push } = this.params;
    this.box = boxOf(shape);
    this.packet = packet(this.box, orbit, width, push);
    // What is too small to be seen is left out of the sum for each picture.
    this.terms = this.packet.shares.map(([a, b], n) => [n, a, b]).filter(([, a, b]) => a * a + b * b > 1e-6);
  }
  advance(by) {
    this.t += by;
  }
  seek(t) {
    this.t = t;
  }
  frame() {
    const { box, params } = this;
    const { x, y, states, strips } = box;
    const [mx, my] = [x.length, y.length];
    const [nx, ny] = [2 * mx + 2, 2 * my + 2]; // with a row of nothing all round, for the walls
    const time = this.t / FS;
    const single = params.mode === "eigenstate";
    const now = states[params.level - 1];
    // The wave on one quarter, class by class.
    const parts = CLASSES.map(() => null);
    const add = ({ psi, kind }, a, b) => {
      const [re, im] = (parts[kind] ??= [new Float64Array(psi.length), new Float64Array(psi.length)]);
      for (let q = 0; q < psi.length; q++) {
        re[q] += a * psi[q];
        im[q] += b * psi[q];
      }
    };
    let back = 1; // |⟨ψ(0)|ψ(t)⟩|²
    if (single) add(now, cos((now.k ** 2 / 2) * time), -sin((now.k ** 2 / 2) * time));
    else {
      let [u, v] = [0, 0];
      for (const [n, a, b] of this.terms) {
        const [c, s] = [cos((states[n].k ** 2 / 2) * time), -sin((states[n].k ** 2 / 2) * time)];
        add(states[n], a * c - b * s, a * s + b * c);
        u += (a * a + b * b) * c;
        v += (a * a + b * b) * s;
      }
      const held = this.terms.reduce((sum, [, a, b]) => sum + a * a + b * b, 0);
      back = (u * u + v * v) / (held * held);
    }
    // And over the whole box.
    const data = new Float32Array(2 * nx * ny);
    parts.forEach((part, n) => {
      if (!part) return;
      const [[re, im], [px, py]] = [part, CLASSES[n]];
      for (const [a, b] of SIGNS) {
        const sign = flip(px, a) * flip(py, b);
        for (let i = 0, q = 0; i < mx; i++) {
          const column = (a ? mx - i : mx + 1 + i) * ny;
          for (let j = 0; j < my; j++, q++) {
            const p = 2 * (column + (b ? my - j : my + 1 + j));
            data[p] += sign * re[q];
            data[p + 1] += sign * im[q];
          }
        }
      }
    });
    const line = (n) => Float64Array.from({ length: n }, (_, i) => (i - (n - 1) / 2) * STEP);
    const grid = { x: line(nx), y: line(ny), nx, ny, dx: STEP, dy: STEP };
    const k = single ? now.k : sqrt(2 * this.packet.mean);
    let density = null;
    if (params.view !== "wave") {
      density = new Float32Array(nx * ny);
      for (let q = 0; q < density.length; q++) density[q] = data[2 * q] ** 2 + data[2 * q + 1] ** 2;
      if (params.view === "blurred") density = blurred(density, nx, ny, (BLUR * 2 * PI) / k);
    }
    const { covers, shares, gathered, usual, much, best } = strips[params.orbit];
    const n = params.level - 1;
    const path = PATHS[params.shape][params.orbit];
    return {
      grid, data, density, spare: density ? [data, density] : [data], area: BOXES[params.shape].area,
      ball: along(path, (single ? now.k : params.push) * time), // where a ball of the same speed would be
      k: now.k, energy: (now.k ** 2 / 2) * MEV, of: now.of.join(), covers, share: shares[n], gathered: gathered[n], usual, much, best,
      values: gathered, ks: box.k, sides: box.sides[params.orbit], back, caught: this.packet.caught, mean: this.packet.mean * MEV,
    };
  }
}

// --- the picture --------------------------------------------------------------------------------------------------------------------------
/** The density in colour, on the place that `lay` made, and nothing outside the walls. */
function paintDensity(c, { frame, params, theme, keep }, on, corner) {
  const { grid, density, area } = frame;
  const all = { i0: 0, i1: grid.nx, j0: 0, j1: grid.ny };
  const [W, H] = [2 * grid.nx - 1, 2 * grid.ny - 1];
  const fine = (keep.fine = finer(density, 1, 0, grid, all, keep.fine));
  const { has } = BOXES[params.shape];
  const map = mapOf(theme.light ? "heat" : "lipari", theme);
  const most = (params.view === "blurred" ? 2.6 : 5.5) / area; // in a wave with no order to it the usual is 1 / area, with a few peaks at eight times that
  const [width, height] = on.turned ? [H, W] : [W, H];
  pixels(c, {
    width, height, at: corner, keep: (keep.dense ??= {}),
    fill: (out) => {
      for (let i = 0, q = 0; i < W; i++) {
        const x = grid.x[0] + (i * grid.dx) / 2;
        for (let j = 0; j < H; j++, q++) {
          const p = 4 * (on.turned ? (W - 1 - i) * width + (H - 1 - j) : (H - 1 - j) * width + i);
          const y = grid.y[0] + (j * grid.dy) / 2;
          const at = 3 * round(255 * min(max(fine[q], 0) / most, 1) ** 0.8);
          const within = has(x, y);
          for (let n = 0; n < 3; n++) out[p + n] = within ? map[at + n] : theme.tone(n, 0);
          out[p + 3] = 255;
        }
      }
    },
  });
}

function draw(c, state) {
  const { frame, params, theme } = state;
  const on = lay(SHEET, state, 10);
  const { grid } = frame;
  const ends = [on.put(grid.x[0] - grid.dx / 4, grid.y[0] - grid.dy / 4), on.put(grid.x[grid.nx - 1] + grid.dx / 4, grid.y[grid.ny - 1] + grid.dy / 4)];
  const [left, right] = [min(ends[0][0], ends[1][0]), max(ends[0][0], ends[1][0])];
  const [up, down] = [min(ends[0][1], ends[1][1]), max(ends[0][1], ends[1][1])];
  const corner = [left, up, right - left, down - up];
  if (frame.density) paintDensity(c, state, on, corner);
  else {
    drawTable(c, {
      grid, data: frame.data, V: (state.keep.flat ??= new Float64Array(1)).length === grid.nx * grid.ny ? state.keep.flat : (state.keep.flat = new Float64Array(grid.nx * grid.ny)),
      version: params.shape, crop: { i0: 0, i1: grid.nx, j0: 0, j1: grid.ny }, on: { turned: on.turned, at: corner }, theme, keep: state.keep, gain: 2.6,
    });
  }
  const put = (points) => points.map(([x, y]) => on.put(x, y));
  if (params.path === "on") {
    polyline(c, put(PATHS[params.shape][params.orbit]), theme.veil(0.8), max(1.1, min(0.03 * on.k, 2)), [5, 6]);
    const [x, y] = on.put(...frame.ball);
    disc(c, x, y, max(3.5, min(0.12 * on.k, 7)), theme.strong);
  }
  polyline(c, put(BOXES[params.shape].line), theme.strong, max(1.6, min(0.055 * on.k, 3)));
  c.font = `15px ${SANS}`;
  c.fillStyle = theme.ink;
  c.textAlign = "left";
  c.fillText(params.mode === "packet" ? "A packet" : `Level ${params.level}`, 8, on.at[1] + 12);
}

const frameOf = ({ w, h }) => [34, 18, w - 34 - 8, h - 18 - 30];
const topOf = ({ values }) => Math.ceil(5 * max(...values)) / 5 + 0.1;
const spanOf = (params, { ks }) => (params.shape === "stadium" ? 10.5 : Math.ceil(ks.at(-1)));
/**
 * Every level as a dot, by its wavenumber and how much of it is along the path. In the stadium those with the symmetry of the level that shows stand out,
 * and the marks along the top say where a wave of that symmetry is in step.
 */
function chart(c, state) {
  const { frame, params, theme } = state;
  const [x, y, w, h] = frameOf(state);
  const [end, top] = [spanOf(params, frame), topOf(frame)];
  const X = (k) => x + (k / end) * w;
  const Y = (v) => y + h - (v / top) * h;
  polyline(c, [[x, y], [x, y + h], [x + w, y + h]], theme.rule, 1);
  polyline(c, [[x, Y(1)], [x + w, Y(1)]], theme.soft, 1, [4, 4]);
  c.font = `12px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "right";
  for (let v = 1; v < top; v++) c.fillText(`${v}×`, x - 5, Y(v) + 4);
  c.textAlign = "center";
  for (let k = 2; k < end; k += end > 12 ? 4 : 2) {
    polyline(c, [[X(k), y + h], [X(k), y + h + 4]], theme.rule, 1);
    c.fillText(String(k), X(k), y + h + 15);
  }
  c.fillText("wavenumber k, 1/nm", x + w / 2, y + h + 28);
  const single = params.mode === "eigenstate";
  const apart = single && params.shape === "stadium";
  if (apart && !never(params.orbit, frame.of.split(","))) {
    const each = 1 / waves(params.orbit, 1);
    for (let n = inStep(params.orbit, frame.of.split(","), 2); n * each < end; n += 2) if (n > 0) polyline(c, [[X(n * each), y - 11], [X(n * each), y - 3]], theme.soft, 1);
  }
  const size = w > 420 ? 1.9 : 1.4;
  const side = frame.sides[params.level - 1];
  for (const front of [false, true]) {
    frame.values.forEach((v, n) => {
      if ((!apart || frame.sides[n] === side) !== front) return;
      const high = params.shape === "stadium" && n >= FROM - 1 && v >= frame.much;
      disc(c, X(frame.ks[n]), Y(v), high ? size + 0.7 : size, front ? (high ? theme.strong : theme.bar) : theme.line);
    });
  }
  if (single) {
    const [px, py] = [X(frame.k), Y(frame.gathered)];
    disc(c, px, py, 6, null, theme.strong, 2);
    polyline(c, [[px, y - 2], [px, py - 6]], theme.veil(0.45), 1);
  }
}
/** The level whose dot is nearest to a press on the chart. */
function pick(point, state, view) {
  const { frame, params } = state;
  const [x, y, w, h] = frameOf(state);
  let [near, best] = [30, 0];
  frame.values.forEach((v, n) => {
    const far = hypot(x + (frame.ks[n] / spanOf(params, frame)) * w - point.x, y + h - (v / topOf(frame)) * h - point.y);
    if (far < near) [near, best] = [far, n + 1];
  });
  if (best) view.set({ mode: "eigenstate", level: best });
  return best > 0;
}

const WORDS = {
  stadium: { bowtie: "the bow-tie", horizontal: "the path across", vertical: "the way up and down" },
  circle: { bowtie: "the slanting diameter", horizontal: "the diameter across", vertical: "the upright diameter" },
};
const percent = (v) => `${round(100 * v)}%`;
const times = (v) => `${v.toFixed(2)}×`;

function story(frame, params) {
  const { shape, mode, orbit, level } = params;
  const path = WORDS[shape][orbit];
  if (mode === "packet") {
    if (shape === "circle") return "The packet spreads out here too, but its turning about the middle never changes. It goes on running through the middle, and more of it comes back to where it began than in the stadium.";
    return orbit === "vertical"
      ? "The packet goes up and down between the straight walls. It spreads, but only slowly does it leave this family of paths, so now and then a good part of it is back where it began."
      : `The packet sets out along ${path} with a ball of the same speed. At first they go together. Then each bounce off a cap spreads the wave, and before the ball is round once the wave is all over the stadium. Little of it is ever back at the start at once.`;
  }
  const lies = `${percent(frame.share)} of level ${level} lies within ${TUBE} nm of ${path}, a strip with ${percent(frame.covers)} of the room`;
  if (shape === "circle") return `${lies}. Whatever gathers here is no scar. A state of the circle has a definite amount of turning about the middle, half of it each way round, and those with little of it keep to the middle.`;
  const [high, usual] = [frame.gathered >= frame.much, frame.gathered >= frame.usual ? "not much more than usual" : "no more than usual"];
  if (never(orbit, frame.of.split(","))) return `${lies}. This state is zero all along the middle line, because its lower half is the opposite of its upper half. So it cannot have a scar across.`;
  if (level < FROM) return `${lies}. A wave this low is ${((2 * PI) / frame.k).toFixed(1)} nm long, too coarse for the eye to tell a path in it. The hunt starts at level ${FROM}.`;
  if (kindOf(shape, orbit) === "bouncing-ball") {
    return high
      ? `${lies}. This is a bouncing-ball mode and not a scar: a ball between the straight walls goes up and down wherever it starts, and one a hair off stays near.`
      : `${lies}. That is ${usual} for this box.`;
  }
  return high
    ? `${lies}. That is a scar. A ball a hair off this path would soon have left it, and yet the wave gathers there.`
    : `${lies}. That is ${usual}. This one has no scar here, like most.`;
}

const hunts = (orbit) => ({ mode, shape, orbit: now }) => mode === "eigenstate" && shape === "stadium" && (now === "vertical") === (orbit === "vertical");
const nextOf = ({ orbit, level }) => ({ level: next(STRONGEST[orbit], level) });

export default define({
  name: "scars",
  shape: "tall",
  title: "Quantum scars",
  tab: "Scars",
  kind: "research",
  line: "In a chaotic stadium, some states gather along the few paths that repeat.",
  model: "One electron between hard walls, in its lowest 500 states. It leaves out other electrons, and soft or rough edges.",
  thumb: { from: 0, to: 28.494, seconds: 8, fade: 0, width: 520 }, // once round for the ball
  params: {
    shape: choice("Box", [["stadium", "Stadium"], ["circle", "Circle"]], "stadium"),
    mode: choice("Show", [["eigenstate", "One state"], ["packet", "A packet let go"]], "eigenstate", { brings: (mode) => ({ view: mode === "packet" ? "wave" : "density" }) }),
    orbit: choice("Path", [["bowtie", "Bow-tie, or slanting in the circle"], ["horizontal", "Across"], ["vertical", "Up and down"]], "bowtie"),
    level: range("Level", [1, STATES, 1], STRONGEST.bowtie[0], { whole: true, off: ({ mode }) => mode !== "eigenstate", text: (v) => String(round(v)) }),
    view: choice("Picture", [["density", "How likely it is there"], ["blurred", "The same, blurred"], ["wave", "The wave, hue for phase"]], "density"),
    path: choice("The path and a ball on it", [["on", "Shown"], ["off", "Hidden"]], "on", { look: true }),
    width: range("Packet width", [0.4, 1, 0.05], 0.6, {
      as: "width", advanced: true, off: ({ mode }) => mode !== "packet", text: (v) => `${v.toFixed(2)} nm`, note: "How wide the packet is when it is let go. A narrow one spreads sooner.",
    }),
    push: range("Push", [1.5, 6, 0.1], 4, {
      advanced: true, off: ({ mode }) => mode !== "packet", text: (v) => `${v.toFixed(1)} /nm`, note: "The wavenumber it is let go with. More of it makes shorter waves and a faster packet.",
    }),
  },
  clock: { unit: "fs", step: 1, most: 4, pace: ({ mode }) => (mode === "packet" ? 10 : 2.5), end: 280, rest: 2 },
  still: 3,
  heavy: true, // the 500 states of a box take a second or two, in a worker
  simulate: (params) => new Scars(params),
  readings: ({ k, energy, share, covers, gathered, usual, best, back, caught, mean }) => ({ k, energy, share, covers, gathered, usual, best, back, caught, mean }),
  presets: {
    "A scar on the bow-tie": { shape: "stadium", mode: "eigenstate", orbit: "bowtie", level: STRONGEST.bowtie[0], view: "density" },
    "The same, blurred": { shape: "stadium", mode: "eigenstate", orbit: "bowtie", level: STRONGEST.bowtie[0], view: "blurred" },
    "A scar across": { shape: "stadium", mode: "eigenstate", orbit: "horizontal", level: STRONGEST.horizontal[0], view: "density" },
    "A bouncing-ball mode": { shape: "stadium", mode: "eigenstate", orbit: "vertical", level: STRONGEST.vertical[0], view: "density" },
    "No scar": { shape: "stadium", mode: "eigenstate", orbit: "bowtie", level: 446, view: "density" },
    "A packet let go": { shape: "stadium", mode: "packet", orbit: "bowtie", view: "wave" },
    "The circle instead": { shape: "circle", mode: "packet", orbit: "bowtie", view: "wave" },
  },
  buttons: [
    { label: "Next scar", set: nextOf, when: hunts("bowtie"), main: true },
    { label: "Next bouncing ball", set: nextOf, when: hunts("vertical"), main: true },
    { label: "Let a packet go", set: () => ({ mode: "packet" }), when: ({ mode }) => mode === "eigenstate", play: true },
    { label: "Back to the states", set: () => ({ mode: "eigenstate" }), when: ({ mode }) => mode === "packet" },
  ],
  pictures: {
    stage: canvas(draw, {
      hint: "Press a dot for its level.",
      label: "A box with round ends seen from above, and in it how likely the particle is to be at each place, or its wave with hue for phase. A dashed line is a path that a ball could go round for ever, with a ball on it.",
    }),
    chart: canvas(chart, {
      label: "Every level as a dot: its wavenumber across, and upwards how much of it lies along the path against an even spread. Most are near once. The level that shows has a ring. A press on a dot shows that level.",
      hand: { down: pick },
    }),
  },
  words: [
    "A ball in a stadium, two straight walls with a half circle at each end, is chaos in a simple box: two balls let go a hair apart soon have nothing in common. Only a few paths repeat, and nearly all of those are unstable.",
    "A quantum state so high up should then fill the stadium evenly, and most do. Some do not: they stay brighter along a path that repeats, although no ball could keep to it. Eric Heller found them in 1984 and called them scars.",
    STORY,
  ],
  tell: (frame, params) => {
    const { shape, orbit, mode } = params;
    const stadium = shape === "stadium";
    const range_ = [`The usual level, from ${FROM} on`, times(frame.usual)];
    return {
      story: story(frame, params),
      figure: mode === "packet"
        ? [percent(frame.back), "back where it started: its overlap with the start"]
        : [times(frame.gathered), `as much along ${WORDS[shape][orbit]} as in an even spread`],
      key: stadium
        ? `Each dot is a level. Press one to see it.${mode === "eigenstate" ? " Those with the symmetry of this one stand out, and the marks along the top are where a wave of that symmetry is in step with itself on the path. What gathers most is near a mark." : ""}`
        : "Each dot is a level. Press one to see it.",
      rows: mode === "packet"
        ? [
          ["Mean energy", `${round(frame.mean)} meV`],
          ["Held by the states there are", `${(100 * frame.caught).toFixed(1)}%`],
          ["Length of the path", `${long(PATHS[shape][orbit]).toFixed(1)} nm`],
        ]
        : [
          ["Energy", `${round(frame.energy)} meV`],
          ["Wavelength", `${((2 * PI) / frame.k).toFixed(2)} nm`],
          ...(stadium && !never(orbit, frame.of.split(",")) ? [["Waves round the path", `${waves(orbit, frame.k).toFixed(1)}, in step at ${inStep(orbit, frame.of.split(","), waves(orbit, frame.k))}`]] : []),
          range_,
          [stadium ? `The most, level ${STRONGEST[orbit][0]}` : "The most", times(frame.best)],
        ],
    };
  },
  notes: [
    ["What is computed", `The lowest ${STATES} states of one electron between hard walls, each as a sum of plane waves of its own wavelength. Only the wall has to be got right then, and the scaling method of Eduardo Vergini and Marcos Saraceno finds the sums that vanish there, a few states at a time, for levels far above what a grid could reach here. A packet is a sum of these states, each with its phase turning at its own energy, so any time can be shown at once and nothing leaks out.`],
    ["How a scar is measured", `The share of a state that lies within ${TUBE} nm of the path, over the share of the box which that strip covers. An even spread gives 1. The words above call a level a scar if it is among the top twentieth from level ${FROM} on. That line is ours: scarring comes in all strengths. Even in the strongest here more than half of the state is somewhere else.`],
    ["Where scars fall", "A wave that comes back along a path in step with itself can build up there. Half way round the bow-tie it is in the middle again, and goes the mirror image of the way it set out. A state is its own mirror image or the opposite, so the wave must be too. The walls and the caps also shift it on its way: each bounce turns it over, and each focus after a cap sets it back by a quarter of a wave. All that together says that a scar on the bow-tie has a whole number of waves round the path, odd for states that are even left to right, and even for odd ones. For the path across it is a whole number and a half. Of either symmetry they come at regular steps in wavenumber, 0.40 /nm for the bow-tie, which is 31.2 nm round. In step is not enough by itself: most levels near a mark have no scar."],
    ["Bouncing balls", "Between the straight walls a ball can go up and down wherever it starts, and one a hair off drifts away slowly instead of fast. States that gather there are strong and plain to see, but they belong to a whole family of paths, none of them unstable. They are not scars."],
    ["The blurred picture", `A state is a standing wave, so it is all peaks and gaps, half a wavelength apart. Blurring its density over ${BLUR} of a wavelength takes those out and leaves where the state is. Nothing else is done to it. Hide the dashed path to judge for yourself.`],
    ["The circle", "A circle has the same round wall and no chaos: the turning of a ball about the middle never changes. A state then has a definite amount of turning too, $|L|$, though not a direction: the ones here are standing waves, made of equal parts that go round each way. One with little turning reaches the middle, and lies along every diameter. So its chart has high dots too, for a plain reason."],
    ["Size and time", "The box is 12 nm long, about the size of a quantum dot, and the clock counts femtoseconds. Real walls are not infinitely high, so real levels lie a little lower. The ball has the speed that goes with the wavelength, $\\hbar k/m$."],
    ["Checks", "In the circle the levels are the zeros of Bessel functions, with none missing and none twice. In the stadium there are as many as Weyl's law says, all the way up, and the lowest agree to about a hundredth with those found on a grid. Every state that was tried vanishes at the walls to within 3% of its usual size. The strongest scars do lie where a wave comes back in step."],
    ["Where it stops being right", "One electron, with no second one to push on it, between walls that are smooth and infinitely hard. A real quantum dot has soft and uneven edges, which shift its levels and can move a scar from one to another. The levels named here belong to this shape and size, and are not those of a device."],
    ["Where to read more", "E. J. Heller, Physical Review Letters 53, 1515 (1984), for scars. E. Vergini and M. Saraceno, Physical Review E 52, 2204 (1995), for the method. Leonid Bunimovich proved in the 1970s that the stadium is chaotic."],
  ],
});
