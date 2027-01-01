// Catch the electron: a wave crosses the table and spreads as it goes, and a round trap follows your pointer. Get it round the wave,
// slow it down, squeeze as tightly as you dare, and see whether the electron is in there when the time is up.

import { COLOUR } from "./kit/colour.js";
import { STORY, define, range } from "./kit/define.js";
import { disc, percent, polyline } from "./kit/draw.js";
import { inTurn, scale } from "./kit/effects.js";
import { lay, table as drawTable } from "./kit/field.js";
import { canvas } from "./kit/pictures.js";
import { clampTo, label } from "./sandbox.js";
import { Table, count } from "./parts/table.js";

const { cos, exp, floor, hypot, max, min, round, sin } = Math;
export const CHASE = {
  n: [256, 128], length: [57.6, 32], edge: 3.6, dt: 0.02, chunk: 4,
  wide: 3, narrow: 0.35, squeeze: 0.28, open: 0.8, follow: 3, fastest: 6, // the trap's size, how fast it changes, and how it moves
  time: 26, pace: 2.6, rounds: 5, sigma: 1.5, // as long as `time` unless a setting says otherwise
};
const REST = 2.2;

/** A trap of this size, held still, whose ground state has just this much energy above its floor, in the middle of the well. */
export const jitter = (depth, size) => Math.sqrt(depth) / size;
/** What a catch is worth: ten for a trap of width 1, and more the tighter it is. */
export const worth = (size) => max(1, round(10 / (size * size)));

export class Chase {
  t = 0;
  constructor(params, { random }) {
    Object.assign(this, { random, params, table: new Table(CHASE), show: true, rounds: [] });
    this.#start();
  }
  /** Sends in an electron. */
  #start() {
    const { random, show } = this;
    const speed = show ? 2 : 1.7 + 0.9 * random();
    const y = show ? -5 : 14 * random() - 7;
    const turn = show ? 0.3 : (-0.5 * y) / 7 + 0.3 * (random() - 0.5);
    this.electron = { x: -21, y, vx: speed * cos(turn), vy: speed * sin(turn) };
    this.table.throwIn({ x: -21, y, kx: this.electron.vx, ky: this.electron.vy, sigma: this.params.sigma });
    this.trap = show ? { x: -21, y } : { ...(this.target ?? { x: 0, y: 0 }) };
    Object.assign(this, { target: this.target ?? { x: 0, y: 0 }, size: CHASE.wide, held: false, phase: "run", since: 0, steps: 0, curve: [], result: null });
    this.#dig();
  }
  #dig() {
    const { trap: { x, y }, size, table, params: { depth } } = this;
    const key = [x, y, size, depth].join();
    if (key === this.dug) return; // it stands still
    this.dug = key;
    table.shape((a, b) => {
      const d = ((a - x) ** 2 + (b - y) ** 2) / (2 * size * size);
      return d < 20 ? -depth * exp(-d) : 0;
    });
  }
  /** What the show does: it runs along with the electron, brings it to a stop and squeezes until it bursts out. */
  #demonstrate(now) {
    const { x, y, vx, vy } = this.electron;
    const [run, brake] = [6, 7];
    const s = min(max((now - run) / brake, 0), 1);
    const far = now < run ? now : run + brake * (s - (s * s) / 2);
    this.target = { x: x + vx * far, y: y + vy * far };
    this.held = now > run + brake;
  }
  #chunk() {
    const { dt, chunk, wide, narrow, squeeze, open, follow, fastest } = CHASE;
    const h = dt * chunk;
    const { trap } = this;
    if (this.show) this.#demonstrate(this.steps * dt);
    const [dx, dy] = [this.target.x - trap.x, this.target.y - trap.y];
    const k = min(1 - exp(-follow * h), (fastest * h) / (hypot(dx, dy) || 1));
    this.trap = this.show ? { ...this.target } : { x: trap.x + k * dx, y: trap.y + k * dy };
    this.size = min(max(this.size * exp((this.held ? -squeeze : open) * h), narrow), wide);
    this.#dig();
    this.table.advance(chunk);
    this.steps += chunk;
    if (this.steps % (5 * chunk) === 0) this.curve.push([this.inside(), this.size]);
  }
  /** The chance that the electron is in the trap: within twice its width. */
  inside() {
    const { trap: { x, y }, size, table: { grid, psi: { re, im } } } = this;
    let s = 0;
    for (let i = 0, q = 0; i < grid.nx; i++) {
      for (let j = 0; j < grid.ny; j++, q++) if (hypot(grid.x[i] - x, grid.y[j] - y) < 2 * size) s += re[q] * re[q] + im[q] * im[q];
    }
    return s * grid.dA;
  }
  #whistle() {
    const chance = this.inside();
    const caught = this.random() < chance;
    this.result = { caught, chance, size: this.size, points: caught ? worth(this.size) : 0 };
    if (!this.show) this.rounds = [...this.rounds, this.result.points];
    this.phase = "over";
    this.since = 0;
  }
  advance(by) {
    this.t += by;
    for (let left = by; left > 1e-9;) {
      if (this.phase === "over" && !this.show) return;
      const whole = this.phase === "run" ? this.params.seconds : REST;
      const go = min(left, max(whole - this.since, 0)); // a round may have been cut short under way
      this.since += go;
      left -= go;
      if (this.phase === "run") {
        const to = count(this.since * CHASE.pace, CHASE.dt * CHASE.chunk);
        while (this.steps / CHASE.chunk < to) this.#chunk();
      }
      if (this.since < whole - 1e-9) continue;
      if (this.phase === "run") this.#whistle();
      else this.#start();
    }
  }
  // --- what a hand can do ---
  /** Moves the pointer that the trap follows. */
  aim(x, y) {
    if (!this.show) this.target = { x, y };
    else this.waiting = { x, y };
  }
  /** Starts the game, or its next electron. */
  next() {
    if (!this.show && this.phase === "run") return;
    if (this.show || this.rounds.length === CHASE.rounds) this.rounds = [];
    if (this.show) this.target = this.waiting ?? { x: 0, y: 0 };
    this.show = false;
    this.#start();
  }
  squeeze(on) {
    if (!this.show) this.held = on;
  }
  anew() {
    this.show = false;
    this.rounds = [];
    this.#start();
  }
  set(params) {
    this.params = params;
    if (this.phase === "run") this.#dig();
    return true;
  }
  frame() {
    const { table, trap, size, held, show, phase, since, rounds, result, curve, params: { depth, seconds } } = this;
    const { grid: { x, y, nx, ny, dx, dy }, crop, extent, version, V } = table;
    const data = table.texture();
    let peak = 0;
    for (let q = 0; q < data.length; q += 2) peak = max(peak, data[q] ** 2 + data[q + 1] ** 2);
    return {
      grid: { x, y, nx, ny, dx, dy }, crop, extent, data, V: Float32Array.from(V), version, peak: Math.sqrt(peak),
      trap: { ...trap, size }, held, show, phase, since, left: phase === "run" ? max(seconds - since, 0) : 0,
      rounds, result, curve: curve.slice(), inside: phase === "run" ? this.inside() : result.chance, jitter: jitter(depth, size), spare: [data],
    };
  }
}

// --- hands and picture ----------------------------------------------------------------------------------------------------------------
const hand = {
  cursor: "none",
  down(p, state, view) {
    const { frame } = state;
    const on = lay(frame.extent, state);
    if (!on.inside(p.x, p.y)) return false;
    view.act("aim", ...on.find(p.x, p.y));
    if (frame.show || frame.phase !== "run") {
      view.act("next");
      view.play();
    } else if (!p.touch) view.act("squeeze", true); // a finger only leads, and the button squeezes
    return true;
  },
  move(p, state, view) {
    view.act("aim", ...clampTo(state.frame.extent, lay(state.frame.extent, state).find(p.x, p.y)));
    return true;
  },
  over(p, state, view) {
    state.keep.cursor = state.frame.show || state.frame.phase !== "run" ? [p.x, p.y] : null;
    return this.move(p, state, view);
  },
  up(p, state, view) {
    if (!p?.touch) view.act("squeeze", false);
    return true;
  },
  cancel(p, state, view) {
    view.act("squeeze", false);
    return true;
  },
  leave(p, { keep }) {
    keep.cursor = null;
    return true;
  },
  keys: { " ": "Squeeze the trap, or let go" },
  /** Arrow keys lead the trap, the space bar squeezes until it is pressed again, and Enter sends the next electron. */
  key(key, state, view) {
    const { frame } = state;
    const step = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, 1], ArrowDown: [0, -1] }[key];
    if (key === "Enter" || (key === " " && (frame.show || frame.phase !== "run"))) {
      view.act("next");
      view.play();
    } else if (key === " ") view.act("squeeze", !frame.held);
    else if (step) {
      const [a, b] = lay(frame.extent, state).turned ? [step[1], -step[0]] : step;
      view.act("aim", ...clampTo(frame.extent, [frame.trap.x + 3.2 * a, frame.trap.y + 3.2 * b]));
    } else return false;
    return true;
  },
};

function draw(c, state) {
  const { frame, params, theme, keep } = state;
  const { trap, held, phase, result, since, left, inside, show } = frame;
  const on = lay(frame.extent, state);
  drawTable(c, { ...frame, on, theme, keep, gain: 9 * (phase === "over" ? 0.45 : 1) * min(max(0.16 / max(frame.peak, 1e-3), 0.6), 2.4), tallest: 7 });
  c.strokeStyle = theme.line;
  c.lineWidth = 1;
  c.strokeRect(...on.at);
  const [x, y] = on.put(trap.x, trap.y);
  const r = 2 * trap.size * on.k;
  disc(c, x, y, r, null, theme.strong, held ? 3 : 1.75);
  if (phase === "run") {
    label(c, on, theme, percent(inside), x, y - r - 9);
    // The time that is left, along the top edge.
    const [x0, y0, wide] = on.at;
    c.fillStyle = theme.veil(0.75);
    c.fillRect(x0, y0, wide * (left / params.seconds), 3);
  } else {
    disc(c, x, y, r * (1 + 1.2 * min(since, 1)), null, theme.veil(result.caught ? max(1 - since, 0) : 0), 3);
    label(c, on, theme, result.caught ? (show ? "Caught" : `Caught, ${result.points} ${result.points === 1 ? "point" : "points"}`) : "It got away", x, y - r - 9);
  }
  if (keep.cursor) disc(c, ...keep.cursor, 4, theme.veil(0.9));
}

/** How the chance and the size of the trap have run. */
function chart(c, { frame: { curve }, params, theme, w, h }) {
  const n = (params.seconds * CHASE.pace) / CHASE.dt / CHASE.chunk / 5;
  const x = (i) => ((i + 1) / n) * w;
  polyline(c, [[0, h - 1], [w, h - 1]], theme.rule, 1);
  polyline(c, [[0, 3], [w, 3]], theme.line, 1, [3, 4]);
  if (curve.length < 2) return;
  polyline(c, curve.map(([, s], i) => [x(i), h - 1 - (s / CHASE.wide) * (h - 4)]), theme.soft, 2, [5, 5]);
  polyline(c, curve.map(([p], i) => [x(i), h - 1 - p * (h - 4)]), theme.strong, 2);
}

const one = (v) => v.toFixed(1);
export default define({
  name: "catch",
  title: "Catch the electron",
  shape: "full",
  kind: "games",
  line: "Lead a trap to a passing electron and squeeze. Too hard, and it bursts out.",
  thumb: { from: 0, to: 10, seconds: 7, width: 520, hold: 0.6 },
  params: {
    depth: range("Depth of the trap", [1.5, 10, 0.5], 5, { text: one }),
    seconds: range("Seconds in a round", [6, 20, 1], CHASE.time / CHASE.pace, { advanced: true, note: "More time to lead the trap gently, and more for the wave to spread before you get to it." }),
    sigma: range("Width of the electron at the start", [0.8, 2.5, 0.1], CHASE.sigma, { as: "width", advanced: true, text: one, note: "Counts from the next electron on. The narrower it starts, the faster it spreads." }),
  },
  clock: { unit: "s", step: 0.25, most: 0.1, pace: () => 1 },
  still: 4.4,
  heavy: true,
  simulate: (params, { random }) => new Chase(params, { random }),
  readings: ({ inside, trap, rounds }) => ({ inside, size: trap.size, points: rounds.reduce((s, v) => s + v, 0), rounds: rounds.length }),
  again: { label: "New game", act: "anew" },
  sound: {
    needed: true,
    says: "Four ticks a second, higher the more of the electron is in the trap, so you can watch where it goes and hear whether you have it. At the end rising notes say that it was caught, more of them for a tighter trap, and a falling one that it got away.",
    hear: ({ frame, t }, was) => {
      const out = [];
      if (frame.phase === "run" && was.frame.phase === "run") {
        for (let k = floor(4 * was.t + 1e-9) + 1; k <= 4 * t + 1e-9; k++) out.push({ body: "tick", pitch: 300 * 5 ** frame.inside, seconds: 0.07, loud: 0.16 + 0.14 * frame.inside, t: k / 4 });
      }
      if (frame.phase === "over" && was.frame.phase === "run") {
        const { caught, points } = frame.result;
        out.push(...(caught ? inTurn([0, 2, 5, 7, 10, 12].slice(0, 2 + min(floor(points / 10), 4)).map((n) => scale(n, 392)), { loud: 0.2, seconds: 0.5 }) : [{ pitch: 330, to: 110, seconds: 0.6, loud: 0.2 }]));
      }
      return out;
    },
  },
  buttons: [{ label: "Hold: squeeze", hold: ["squeeze", true], release: ["squeeze", false] }],
  pictures: {
    stage: canvas(draw, {
      hand,
      hint: "Press to start, and again to squeeze the trap.",
      label: "A table seen from above. A wave, the electron, crosses it, and a round trap follows your pointer. Press to start, and press again to squeeze. With the keyboard, arrow keys lead the trap, the space bar squeezes and Enter sends the next electron.",
    }),
    chart: canvas(chart, { label: "The chance that the electron is in the trap, and the width of the trap, over this round" }),
  },
  words: [
    "The trap follows your pointer. Get it round the electron while you move along with it, then slow down gently. Hold the mouse button to squeeze, or the button on the picture if you play by touch.",
    STORY,
    "The tighter the trap when the time is up, the more a catch is worth. But a wave in a small space has to have a lot of momentum in it, and that is what bursts out.",
  ],
  tell: ({ show, phase, inside, trap, rounds, result, jitter: shake }, { depth }) => {
    const total = rounds.reduce((s, v) => s + v, 0);
    const over = rounds.length === CHASE.rounds;
    return {
      story: show
        ? "This is a show round. Press on the table to start for real."
        : phase === "over"
          ? `${result.caught ? `Caught, in a trap of width ${result.size.toFixed(2)}. That is ${result.points === 1 ? "one point" : `${result.points} points`}.` : `It was not in the trap. The chance that it would be was ${percent(result.chance)}.`} ${over ? `That was the last of ${CHASE.rounds}: ${total} points. Press for a new game.` : "Press for the next one."}`
          : shake > depth
            ? "So small a trap cannot hold it: the energy of being squeezed is more than the walls are high."
            : inside > 0.8 ? "You have it. Now squeeze, but not too fast." : "Lead the trap to the electron, and move with it.",
      figure: [percent(inside), "chance that it is in the trap"],
      bar: { value: inside, mark: null },
      key: "Line: that chance over the round. Dashed: the width of the trap.",
      rows: [
        ["Points", show ? "–" : String(total)],
        ["Electron", show ? "–" : `${min(rounds.length + (phase === "run" ? 1 : 0), CHASE.rounds)} of ${CHASE.rounds}`],
        ["Width of the trap", trap.size.toFixed(2)],
        ["A catch now is worth", String(worth(trap.size))],
        ["Energy of being squeezed", `${one(shake)} of ${one(depth)} deep`],
      ],
    };
  },
  leavesOut: "One electron without its spin, slow against light, in two dimensions. Nothing else in the room meets it, and the trap is steady but for your hand.",
  notes: [
    ["What is computed", "The Schrödinger equation in two dimensions on 32,768 points, with ħ and the mass set to 1. The trap is a Gaussian hollow in the potential, and it moves and shrinks while the wave is in it. The edges absorb what reaches them."],
    COLOUR,
    ["Why it bursts out", "A wave held to a width $w$ has a spread of momentum of at least $1/2w$, which costs energy. In a small hollow of width $w$ and depth $V$ the lowest state lies about $\\sqrt{V}/w$ above the floor. Once that is close to $V$, hardly anything holds it. Squeezing or jerking too quickly shakes it loose even earlier."],
    ["When the time is up", "Somebody looks inside the ring, whose radius is twice the trap's width. It is caught with just the chance that shows there. A catch is worth ten points at width 1, and as the inverse square of the width otherwise."],
  ],
});
