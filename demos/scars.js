// Quantum scars: a wavepacket in a stadium, whose classical paths are chaotic, and the states that nevertheless
// gather along the few paths that repeat. The same packet in a circle, where nothing is chaotic, is the contrast.
//
// Lengths are in nanometres and the particle is an electron, with ħ = m = 1, as in shapes.js: an energy of 1 is
// 76.2 meV, and a time of 1 is ħ/(76.2 meV) = 8.64 fs. The stadium has radius 3 nm and cap centres 3 nm either
// side of the middle, so it is 12 nm long and 6 nm across. The circle has the same radius.

import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, disc, polyline, signed } from "./kit/draw.js";
import { lay, table as drawTable } from "./kit/field.js";
import { canvas } from "./kit/pictures.js";
import { MEV, hold } from "./shapes.js";

const { PI, cos, sin, exp, min, max, sqrt, round } = Math;
export const STATES = 130; // how many states the packet is built from, and the hunt goes through
const RADIUS = 3; // nm, of the caps and of the circle
const HALF = 3; // nm, from the middle to each cap centre
const TUBE = 0.45; // nm, half the width of the strip around an orbit that the enhancement counts
const FS = 658.2119569 / MEV; // femtoseconds in one unit of time here: ħ in meV·fs, over what an energy of 1 is worth
const SHEET = { x0: -6.7, x1: 6.7, y0: -3.7, y1: 3.7 };

const turn = (n, f) => Array.from({ length: n }, (_, i) => f((2 * PI * i) / n));
const arc = (cx, from) => turn(65, (a) => [cx + RADIUS * cos(from + a / 2), RADIUS * sin(from + a / 2)]);
/** The two boxes, as outlines for `hold`. The stadium is the circle's caps pulled apart, with straight walls between. */
export const BOXES = {
  stadium: [{ how: "add", points: [...arc(HALF, -PI / 2), ...arc(-HALF, PI / 2)] }],
  circle: [{ how: "add", points: turn(128, (a) => [RADIUS * cos(a), RADIUS * sin(a)]) }],
};
/**
 * The paths that repeat, as segments x, y, x, y. Up and down is a family of them, one for each place along the
 * straight walls; the one through the middle is drawn. Across goes through both cap centres and is unstable: a
 * path a hair off it veers away. The bow-tie is launched at 30° and meets the caps at 60° from their centres and crosses itself in the middle.
 *
 * Only the isolated unstable paths, across and the bow-tie, carry Heller scars. Up and down is a marginal
 * family — the parallel straight walls neither focus nor defocus a path a hair to the side — and the states
 * that gather on it are bouncing-ball modes, a different and plainer thing, however high their enhancement.
 */
export const ORBITS = {
  vertical: [0, -RADIUS, 0, RADIUS],
  horizontal: [-(HALF + RADIUS), 0, HALF + RADIUS, 0],
  bowtie: [
    HALF + RADIUS * cos(PI / 3), RADIUS * sin(PI / 3), -HALF - RADIUS * cos(PI / 3), -RADIUS * sin(PI / 3),
    -HALF - RADIUS * cos(PI / 3), -RADIUS * sin(PI / 3), -HALF - RADIUS * cos(PI / 3), RADIUS * sin(PI / 3),
    -HALF - RADIUS * cos(PI / 3), RADIUS * sin(PI / 3), HALF + RADIUS * cos(PI / 3), -RADIUS * sin(PI / 3),
    HALF + RADIUS * cos(PI / 3), -RADIUS * sin(PI / 3), HALF + RADIUS * cos(PI / 3), RADIUS * sin(PI / 3),
  ],
};
/** What gathering on each path means: a Heller scar on an isolated unstable path, or a bouncing-ball mode on the marginal family. */
export const ORBIT_KIND = { vertical: "bouncing-ball", horizontal: "scar", bowtie: "scar" };
/**
 * The segments to draw for a path in a box. The paths belong to the stadium: in the circle the up-and-down and
 * across paths are diameters, drawn only across the circle, and the bow-tie is not drawn at all — its segments
 * would run outside the 3 nm circle, and it is not a path of the circle in any case.
 */
export function drawnOrbit(shape, orbit) {
  if (orbit === "none") return [];
  if (shape !== "circle") return ORBITS[orbit];
  if (orbit === "vertical") return ORBITS.vertical;
  if (orbit === "horizontal") return [-RADIUS, 0, RADIUS, 0];
  return [];
}
/** Where a packet is let go, and which way it is pushed, for each launch: a place and a direction. */
const LAUNCHES = {
  horizontal: [[-3, 0], [1, 0]],
  vertical: [[0, 0], [0, 1]],
  bowtie: [[0, 0], [cos(PI / 6), sin(PI / 6)]],
};

const ready = new Map(); // the states of each box, once worked out: they never change
/** The states of one box, from shapes.js, with the scar enhancement of every state along every orbit. */
export function boxOf(shape) {
  if (!ready.has(shape)) {
    const box = hold(BOXES[shape], null, STATES);
    box.enhancement = Object.fromEntries(Object.keys(ORBITS).map((orbit) => [orbit, enhancement(box, orbit)]));
    ready.set(shape, box);
  }
  return ready.get(shape);
}
/** How far a place is from a segment. */
function fromSegment(x, y, x1, y1, x2, y2) {
  const [vx, vy] = [x2 - x1, y2 - y1];
  const along = min(max(((x - x1) * vx + (y - y1) * vy) / (vx * vx + vy * vy), 0), 1);
  return Math.hypot(x - x1 - along * vx, y - y1 - along * vy);
}
/**
 * For each state, the share of it that lies in a strip TUBE wide either side of the orbit, over the share of the
 * box's area that the strip covers. A state spread evenly gives 1. A gathered one gives two or three.
 */
export function enhancement(box, orbit) {
  const { grid, region, states, area } = box;
  const segments = ORBITS[orbit];
  const inside = [];
  let strip = 0;
  for (let i = 0, q = 0; i < grid.nx; i++) {
    for (let j = 0; j < grid.ny; j++, q++) {
      if (region[q] <= 0) continue;
      let near = Infinity;
      for (let k = 0; k < segments.length; k += 4) near = min(near, fromSegment(grid.x[i], grid.y[j], ...segments.slice(k, k + 4)));
      if (near < TUBE) {
        inside.push(q);
        strip += grid.dA;
      }
    }
  }
  const share = strip / area;
  return Float64Array.from(states, (psi) => (inside.reduce((sum, q) => sum + psi[q] * psi[q], 0) * grid.dA) / share);
}
/** The middle enhancement of the levels from `from` on, so that one state can be set against the usual. */
export const usual = (values, from = 40) => [...values.slice(from)].sort((a, b) => a - b)[Math.floor((values.length - from) / 2)];
/** The level, counting from 1, whose enhancement from `from` on is the greatest: the one the hunt is after. */
export function scarred(values, from = 40) {
  let best = from;
  for (let n = from; n < values.length; n++) if (values[n] > values[best]) best = n;
  return best + 1;
}
/**
 * A Gaussian packet let go at the launch's place, pushed along its direction, as its share of each state:
 * overlaps, the share of the packet that the STATES states hold, and its mean energy. The packet is cut off by
 * the walls and then made whole again, so what is left out is only what higher states would have held.
 */
export function packet(box, launch, width, push) {
  const { grid, region, states, energies } = box;
  const [[x0, y0], [ux, uy]] = LAUNCHES[launch];
  const [re, im] = [new Float64Array(grid.size), new Float64Array(grid.size)];
  let whole = 0;
  for (let i = 0, q = 0; i < grid.nx; i++) {
    for (let j = 0; j < grid.ny; j++, q++) {
      if (region[q] <= 0) continue;
      const [x, y] = [grid.x[i] - x0, grid.y[j] - y0];
      const fall = exp(-(x * x + y * y) / (4 * width * width));
      const phase = push * (ux * x + uy * y);
      re[q] = fall * cos(phase);
      im[q] = fall * sin(phase);
      whole += (re[q] * re[q] + im[q] * im[q]) * grid.dA;
    }
  }
  const shares = states.map((psi) => {
    let [a, b] = [0, 0];
    for (let q = 0; q < grid.size; q++) {
      a += psi[q] * re[q];
      b += psi[q] * im[q];
    }
    return [(a * grid.dA) / sqrt(whole), (b * grid.dA) / sqrt(whole)];
  });
  const caught = shares.reduce((sum, [a, b]) => sum + a * a + b * b, 0);
  const mean = shares.reduce((sum, [a, b], n) => sum + (a * a + b * b) * energies[n], 0) / caught;
  return { shares, caught, mean };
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
    if (params.shape !== was.shape || params.launch !== was.launch || params.width !== was.width || params.push !== was.push) this.#make();
    return true;
  }
  #make() {
    const { shape, launch, width, push } = this.params;
    this.box = boxOf(shape);
    this.packet = packet(this.box, launch, width, push);
    // Only the states that hold enough of the packet are summed each frame; the rest together are below a part in ten thousand.
    this.terms = this.packet.shares.map((share, n) => [n, share]).filter(([, [a, b]]) => a * a + b * b > 1e-6 * this.packet.caught);
  }
  advance(by) {
    this.t += by;
  }
  seek(t) {
    this.t = t;
  }
  /** The wave now, and what the figures say. In eigenstate mode its phase turns at its energy; a packet's phases run apart. */
  frame() {
    const { box, params } = this;
    const { grid, energies } = box;
    const data = new Float32Array(2 * grid.size);
    const time = this.t / FS; // in the units the energies are in
    let back = 1; // |<ψ(0)|ψ(t)>|², for a packet
    if (params.mode === "eigenstate") {
      const psi = box.states[params.level - 1];
      const phase = -energies[params.level - 1] * time;
      const [c, s] = [cos(phase), sin(phase)];
      for (let q = 0; q < grid.size; q++) {
        data[2 * q] = c * psi[q];
        data[2 * q + 1] = s * psi[q];
      }
    } else {
      let [a, b] = [0, 0];
      for (const [n, [x, y]] of this.terms) {
        const phase = -energies[n] * time;
        const [c, s] = [cos(phase), sin(phase)];
        const [u, v] = [x * c - y * s, x * s + y * c];
        const psi = box.states[n];
        for (let q = 0; q < grid.size; q++) {
          data[2 * q] += u * psi[q];
          data[2 * q + 1] += v * psi[q];
        }
      }
      this.packet.shares.forEach(([x, y], n) => {
        const share = x * x + y * y;
        a += share * cos(energies[n] * time);
        b -= share * sin(energies[n] * time);
      });
      back = (a * a + b * b) / (this.packet.caught * this.packet.caught);
    }
    const orbit = params.orbit === "none" ? "vertical" : params.orbit;
    const values = box.enhancement[orbit];
    return {
      grid: { x: grid.x, y: grid.y, nx: grid.nx, ny: grid.ny, dx: grid.dx, dy: grid.dy },
      data, spare: [data], walls: box.walls, area: box.area,
      level: params.level, energy: energies[params.level - 1] * MEV,
      enhancement: values[params.level - 1], usual: usual(values), best: scarred(values), bestValue: max(...values.slice(40)),
      values, orbit, kind: ORBIT_KIND[orbit], shape: params.shape, back, caught: this.packet.caught, mean: this.packet.mean * MEV,
    };
  }
}

// --- the picture -------------------------------------------------------------------------------------------------------------------------------
const lines = (c, on, all, style, width, dash = []) => {
  c.beginPath();
  for (let k = 0; k < all.length; k += 4) {
    c.moveTo(...on.put(all[k], all[k + 1]));
    c.lineTo(...on.put(all[k + 2], all[k + 3]));
  }
  c.setLineDash(dash);
  c.strokeStyle = style;
  c.lineWidth = width;
  c.stroke();
  c.setLineDash([]);
};

function draw(c, state) {
  const { frame, params, theme } = state;
  const on = lay(SHEET, state, 10);
  const { grid } = frame;
  const corner = [on.put(grid.x[0] - grid.dx / 4, grid.y[0] - grid.dy / 4), on.put(grid.x[grid.nx - 1] + grid.dx / 4, grid.y[grid.ny - 1] + grid.dy / 4)];
  const [left, right] = [min(corner[0][0], corner[1][0]), max(corner[0][0], corner[1][0])];
  const [up, down] = [min(corner[0][1], corner[1][1]), max(corner[0][1], corner[1][1])];
  drawTable(c, {
    grid, data: frame.data, V: new Float64Array(grid.nx * grid.ny), version: params.shape, crop: { i0: 0, i1: grid.nx, j0: 0, j1: grid.ny },
    on: { turned: on.turned, at: [left, up, right - left, down - up] }, theme, keep: state.keep, gain: 2.6, tallest: 200 / MEV,
  });
  lines(c, on, drawnOrbit(params.shape, params.orbit), theme.veil(0.85), max(1.4, min(0.05 * on.k, 2.6)), [6, 5]);
  lines(c, on, frame.walls, theme.strong, max(1.6, min(0.055 * on.k, 3)));
  c.font = `15px ${SANS}`;
  c.fillStyle = theme.ink;
  c.textAlign = "left";
  const what = params.mode === "eigenstate" ? `Level ${frame.level} · ${signed(frame.energy, 0)} meV` : params.shape === "stadium" ? "A packet in the stadium" : "The same packet in a circle";
  c.fillText(what, on.at[0] + 6, on.at[1] + 16);
  if (params.mode === "eigenstate") {
    c.font = `13px ${SANS}`;
    c.fillStyle = theme.soft;
    c.fillText(`${frame.enhancement.toFixed(2)}× as much along the orbit as an even spread`, on.at[0] + 6, on.at[1] + 34);
  }
}

/** The enhancement of every level along the orbit that is showing: the hunt, as a chart. */
function chart(c, { frame, theme, w, h }) {
  const { values, level, usual: middle } = frame;
  const [left, right, top, base] = [34, w - 8, 10, h - 24];
  const most = max(3, frame.bestValue * 1.1);
  const X = (n) => left + ((n - 1) / (values.length - 1)) * (right - left);
  const Y = (v) => base - (min(v, most) / most) * (base - top);
  polyline(c, [[left, top], [left, base], [right, base]], theme.rule, 1);
  polyline(c, [[left, Y(1)], [right, Y(1)]], theme.soft, 1, [4, 4]); // an even spread
  polyline(c, [[left, Y(middle)], [right, Y(middle)]], theme.rule, 1, [2, 4]);
  values.forEach((v, n) => polyline(c, [[X(n + 1), base], [X(n + 1), Y(v)]], n + 1 === level ? theme.strong : theme.bar, n + 1 === level ? 2.5 : 1.1));
  disc(c, X(frame.best), Y(frame.bestValue), 4, theme.strong);
  c.font = `12px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "right";
  c.fillText("1×", left - 5, Y(1) + 4);
  c.fillText(`${most.toFixed(0)}×`, left - 5, top + 4);
  c.textAlign = "left";
  c.fillText("level 1", left, h - 8);
  c.textAlign = "right";
  c.fillText(String(values.length), right, h - 8);
  c.fillText("along the orbit, against an even spread", right, top + 4);
}

const ORBIT_WORDS = { vertical: "the up-and-down path", horizontal: "the path across", bowtie: "the bow-tie path" };

export default define({
  name: "scars",
  title: "Quantum scars",
  tab: "Scars",
  kind: "educational",
  line: "In a chaotic stadium, some states gather along the few paths that repeat.",
  thumb: { from: 0, to: 90, seconds: 8, width: 520 },
  params: {
    shape: choice("Box", [["stadium", "Stadium"], ["circle", "Circle"]], "stadium"),
    mode: choice("Show", [["packet", "A packet let go"], ["eigenstate", "One state, hunted"]], "packet"),
    launch: choice("Let go", [["horizontal", "Across, along the long path"], ["vertical", "Up, between the straight walls"], ["bowtie", "Diagonally, round the bow-tie"]], "bowtie", {
      off: ({ mode }) => mode !== "packet",
    }),
    orbit: choice("Path that repeats", [["vertical", "Up and down (bouncing-ball family)"], ["horizontal", "Across (unstable)"], ["bowtie", "Bow-tie (unstable)"], ["none", "None drawn"]], "bowtie"),
    level: range("Level", [1, STATES, 1], 83, { whole: true, off: ({ mode }) => mode !== "eigenstate", text: (v) => String(round(v)) }),
    width: range("Packet width", [0.4, 1, 0.05], 0.6, {
      advanced: true, text: (v) => `${v.toFixed(2)} nm`, note: "How wide the packet is when it is let go. A narrower one holds higher states, and spreads the sooner.",
    }),
    push: range("Push", [1.5, 4, 0.1], 3, {
      advanced: true, text: (v) => `${v.toFixed(1)} /nm`, note: "The wavenumber it is let go with, so its mean energy goes as half its square. More push, shorter waves, finer scars.",
    }),
  },
  clock: { unit: "fs", step: 2, most: 4, pace: () => 14, end: 280, rest: 2 },
  still: 24,
  heavy: true, // the states of a box take a second or so to find, in a worker
  backends: ["rust", "js"], // Rust finds them in about half the time, as in the eigenstate sandbox
  simulate: (params) => new Scars(params),
  readings: ({ level, energy, enhancement, usual: middle, best, back, caught, mean }) => ({ level, energy, enhancement, usual: middle, best, back, caught, mean }),
  presets: {
    "A Heller scar": { shape: "stadium", mode: "eigenstate", orbit: "bowtie", level: 83 },
    "A bouncing-ball mode": { shape: "stadium", mode: "eigenstate", orbit: "vertical", level: 102 },
    "The circle instead": { shape: "circle", mode: "packet", launch: "bowtie", orbit: "none" },
  },
  buttons: [
    // Through the run's settings, not the simulation alone, so the level control, sharing and saving agree.
    // The label follows the path: only an isolated unstable path in the stadium has scars to find.
    { label: "Find a scar", set: ({ shape, orbit }) => ({ mode: "eigenstate", level: scarred(boxOf(shape).enhancement[orbit]) }), when: ({ mode, shape, orbit }) => mode === "eigenstate" && shape === "stadium" && ORBIT_KIND[orbit] === "scar" },
    { label: "Find a bouncing-ball mode", set: ({ shape }) => ({ mode: "eigenstate", level: scarred(boxOf(shape).enhancement.vertical) }), when: ({ mode, shape, orbit }) => mode === "eigenstate" && shape === "stadium" && ORBIT_KIND[orbit] !== "scar" },
    { label: "Find the most gathered", set: ({ shape, orbit }) => ({ mode: "eigenstate", level: scarred(boxOf(shape).enhancement[orbit === "none" ? "vertical" : orbit]) }), when: ({ mode, shape }) => mode === "eigenstate" && shape === "circle" },
    { label: "Hunt the states", set: () => ({ mode: "eigenstate" }), when: ({ mode }) => mode === "packet" },
    { label: "Let a packet go", set: () => ({ mode: "packet" }), when: ({ mode }) => mode === "eigenstate" },
  ],
  pictures: {
    stage: canvas(draw, {
      label: "A wave in a stadium, or in a circle of the same radius, with a dashed path that repeats drawn over it. Colour is the phase of the wave and brightness its size. In one mode a packet is let go and bounces about; in the other, one state at a time is shown, and some of them gather along the dashed path.",
    }),
    chart: canvas(chart, { label: "How much of each level lies along the path that repeats, against an even spread. Most levels are near once; a few stand two or three times as high. On an isolated unstable path those are Heller scars; up and down, they are bouncing-ball modes of the marginal family between the straight walls." }),
  },
  words: [
    "A ball bouncing in a stadium — a rectangle with a semicircle at each end — never settles: two balls let go a hair apart soon have nothing in common. That is chaos, in a box with no corners to blame. A ball in a circle, by contrast, keeps its turning for ever.",
    "So a quantum state in the stadium might be expected to spread itself evenly, and most do. But a few do not: they gather along the rare isolated paths that repeat exactly, as if the wave remembered them, though a ball a hair off such a path veers away. Eric Heller found them in 1984 and called them scars. Not every gathered state is one: between the parallel straight walls there is a whole family of up-and-down paths, and the states that gather there are bouncing-ball modes, a plainer thing. Let a packet go, then hunt through the states and tell the two apart in the chart.",
    STORY,
  ],
  tell: (frame, params) => {
    const path = ORBIT_WORDS[frame.orbit];
    // Only an isolated unstable path in the stadium carries Heller scars. Up and down is the marginal
    // bouncing-ball family, and in the circle gathering is separability; neither is a scar, however high it reads.
    const scarPath = params.shape === "stadium" && frame.kind === "scar";
    const bestWords = scarPath ? "Most scarred, from 41 on" : params.shape === "stadium" ? "Most gathered bouncing-ball mode, from 41 on" : "Most gathered, from 41 on";
    const key = scarPath
      ? "Every level's share along the path, against an even spread. The ringed one is the most scarred from level 41 on."
      : params.shape === "stadium"
        ? "Every level's share along the up-and-down family, against an even spread. The ringed one is the most gathered bouncing-ball mode from level 41 on — not a Heller scar."
        : "Every level's share along the strip, against an even spread. The ringed one is the most gathered from level 41 on; in the circle that is separability, not a scar.";
    if (params.mode === "eigenstate") {
      const gathered = frame.enhancement > 2 * frame.usual;
      const story = params.shape === "circle"
        ? `Level ${frame.level} holds ${frame.enhancement.toFixed(2)} times an even share along ${path}, against a usual ${frame.usual.toFixed(2)}. In the circle that gathering is separability — each state has a definite turning — not a scar: nothing here is chaotic for a scar to be a memory of.`
        : frame.kind === "bouncing-ball"
          ? gathered
            ? `This is a bouncing-ball mode, not a Heller scar: ${frame.enhancement.toFixed(1)} times as much of it lies along ${path} as an even spread would put there, where the usual level manages about ${frame.usual.toFixed(1)}. But up and down is a whole family of paths between the parallel straight walls, neither focusing nor defocusing — marginal, not isolated and unstable — so gathering there is the plainer thing. For a scar, choose the bow-tie or across.`
            : `Level ${frame.level} is spread much as the others are along ${path}: ${frame.enhancement.toFixed(2)} times an even share, against a usual ${frame.usual.toFixed(2)}. The most gathered bouncing-ball mode reaches ${frame.bestValue.toFixed(1)} times, at level ${frame.best} — still not a Heller scar, because the up-and-down paths are a marginal family.`
          : gathered
            ? `This one is scarred: ${frame.enhancement.toFixed(1)} times as much of it lies along ${path} as an even spread would put there, where the usual level manages about ${frame.usual.toFixed(1)}. The path is isolated and unstable — a ball a hair off it veers away — and still the wave gathers on it. That is Heller's scar.`
            : `Level ${frame.level} is spread much as the others are: ${frame.enhancement.toFixed(2)} times an even share along ${path}, against a usual ${frame.usual.toFixed(2)}. Keep hunting, or press Find a scar: the best of them reaches ${frame.bestValue.toFixed(1)} times, at level ${frame.best}.`;
      return {
        story,
        figure: [`${frame.enhancement.toFixed(2)}×`, `along ${path}, against an even spread`],
        key,
        rows: [
          ["Level", `${frame.level} of ${STATES}`],
          ["Energy", `${signed(frame.energy, 0)} meV`],
          ["The usual level", `${frame.usual.toFixed(2)}×`],
          [bestWords, `level ${frame.best}, ${frame.bestValue.toFixed(2)}×`],
        ],
      };
    }
    return {
      story: params.shape === "stadium"
        ? "The packet starts along a path that repeats, and for the first few crossings it holds together, guided by it. Then the chaos takes it: it spreads over the whole stadium, and only in part and now and then does it come back to where it began. The states it is made of include the scarred ones, which is why it remembers the path at all."
        : "In the circle nothing is chaotic: the packet keeps its turning, runs round the wall, and comes back to itself far more completely. Switch back to the stadium and the same packet falls apart — the difference is the shape alone, and the scars are what little order the stadium keeps.",
      figure: [`${round(100 * frame.back)}%`, "back where it started, overlap with the start"],
      key,
      rows: [
        ["Mean energy", `${signed(frame.mean, 0)} meV`],
        ["In the states there are", `${round(100 * frame.caught)}% of the packet`],
        [bestWords, `level ${frame.best}, ${frame.bestValue.toFixed(2)}× along ${path}`],
      ],
    };
  },
  notes: [
    ["What is computed", `The lowest ${STATES} states of one electron between hard walls, by the same signed-distance walls as the eigenstate sandbox, on a grid of some 4,200 points inside the box. A packet is the sum of those states with the overlaps it starts with, each phase turning at its own energy, so it can be shown at any time at once and nothing leaks through the walls. The figures say how much of the packet those states hold; at the usual width and push it is more than 99%.`],
    ["The enhancement", `For each state, the share of it within ${TUBE} nm of the path, divided by the share of the box's area that strip covers. An even spread gives 1. The chart shows every level, and the usual one is the middle of levels 41 to ${STATES}: below that the waves are too long to gather on a path. The highest reading of all is a bouncing-ball mode, about two and a half times an even spread along the up-and-down family; the best Heller scar, on the bow-tie, reaches about 1.65 times, and across about 2.3 times.`],
    ["Why the circle is different", "A circle's states are not scarred but separable: each has a definite turning, and some gather along a diameter for that plain reason, which is why its chart has high bars too. Nothing in the circle is chaotic, so there is nothing for a scar to be a memory of. The stadium and the circle here have the same radius; the stadium has more area, so its levels lie closer together."],
    ["The paths", "Up and down between the straight walls is a family of repeating paths, one for each place along them, and the middle one is drawn. It is marginal: a path a hair to the side is neither focused back nor driven away, so the states that gather there are bouncing-ball modes, not Heller scars. Across, through both cap centres, is a single isolated path and unstable, as is the bow-tie, launched at 30°, meeting the caps at 60° from their centres and crossing itself in the middle; gathering on either of those is a scar. A packet let go along any of them is guided by it for a few crossings, the more so the narrower it is across the path. In the circle the stadium paths are not drawn beyond its wall: up-and-down and across become diameters, and the bow-tie, which is not a path of the circle, is not drawn."],
    ["Time and size", `The box is 12 nm long, a quantum dot's size, and the clock counts femtoseconds of the electron's own time, slowed some ten billion times to watch. A packet crosses the stadium in about 40 fs. Real walls are not infinitely high, so real levels lie a little lower than these.`],
    ["Where scars were found", "E. J. Heller, Physical Review Letters 53, 1515 (1984), for states gathering on isolated unstable periodic orbits in the stadium that Leonid Bunimovich had shown to be chaotic. The bouncing-ball modes of the parallel walls were already familiar as a marginal family, and are not what Heller named. Scars have since been seen in microwave cavities, in ripples on water, and in the states of atoms held in shaped traps."],
  ],
});
