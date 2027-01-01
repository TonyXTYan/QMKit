// Mini golf with a wave: a putt sends it round, over and through what stands on the green, and the cup soaks up what reaches it. When
// the wave has run its time somebody looks. Either the ball is in the cup, or it lies where it was found and is putted from there.

import { COLOUR } from "./kit/colour.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { disc, percent, polyline } from "./kit/draw.js";
import { inTurn } from "./kit/effects.js";
import { lay, table as drawTable } from "./kit/field.js";
import { canvas } from "./kit/pictures.js";
import { aim, clampTo, label, pulled } from "./sandbox.js";
import { Table, count, soft } from "./parts/table.js";

const { abs, hypot, max, min } = Math;
export const GREEN = { n: [256, 128], length: [57.6, 32], edge: 0, dt: 0.02, half: [24.5, 11.5], wall: 40, cup: 1.4, soak: 9, blur: 0.6, run: 14, pace: 2.8 };
const WALL = 40;

/** The holes: where the ball starts and the cup is, what stands between, par, and a putt that shows how it might be done. */
export const HOLES = [
  { name: "Straight on", par: 2, tee: [-19, 0], cup: [15, 0], ground: () => 0, putt: [4.8, 0] },
  {
    name: "Off the bank", par: 3, tee: [-19, -6], cup: [17, -6], putt: [3.6, 3],
    ground: (x, y, over) => WALL * soft(abs(x + 1) - 0.8, over) * soft(y - 2.5, over),
  },
  {
    name: "Over the hill", par: 3, tee: [-19, 0], cup: [16, 0], putt: [4.7, 0], // the top is at 7.5
    ground: (x, y) => 7.5 * Math.exp(-((x - 1) ** 2) / 18 - y ** 2 / 60),
  },
  {
    name: "Through the wall", par: 4, tee: [-17, 0], cup: [13, 0], putt: [4.4, 0], // higher than any putt can climb, and thin
    ground: (x, y, over) => 16 * soft(abs(hypot(x - 13, y) - 4) - 0.17, over),
  },
  {
    name: "Two doors", par: 3, tee: [-19, 0], cup: [14, 0], putt: [4, 0],
    ground: (x, y, over) => WALL * soft(abs(x + 3) - 0.6, over) * (1 - soft(abs(abs(y) - 3.2) - 1.3, over)),
  },
  {
    name: "Pinball", par: 5, tee: [-20, 0], cup: [19, 0], putt: [4.8, 0.5],
    ground: (x, y, over) => {
      let v = 0;
      for (let i = 0; i < 4; i++) for (let j = -2; j <= 2; j++) v = max(v, WALL * soft(hypot(x + 9 - 6 * i, y - 6.4 * (j + (i & 1) / 2)) - 0.9, over));
      return v;
    },
  },
];
const holeOf = (name) => HOLES[name - 1];

/** Seconds the result stands before a show putt starts over, and before the ball can be putted again. */
const REST = 1.8;

/** The green with its clock, in seconds, and the score card. Until somebody putts it shows a putt of its own, over and over. */
export class Golf {
  t = 0;
  constructor(params, { random }) {
    Object.assign(this, { random, params, card: {}, show: true });
    this.#open();
    this.#go(this.hole.putt);
  }
  get hole() {
    return holeOf(this.params.hole);
  }
  /** Sets up the hole with the ball on its tee. */
  #open() {
    const { half, soak, dt } = GREEN;
    const size = this.params.cup ?? GREEN.cup;
    const { ground, cup: [a, b], tee } = this.hole;
    const table = (this.table = new Table(GREEN));
    const { grid } = table;
    const over = 0.35 * grid.dx;
    table.shape((x, y) => max(ground(x, y, over), WALL * soft(min(half[0] - abs(x), half[1] - abs(y)), over)));
    table.mask = new Float64Array(grid.size);
    for (let i = 0, q = 0; i < grid.nx; i++) for (let j = 0; j < grid.ny; j++, q++) table.mask[q] = Math.exp(-soak * dt * soft(hypot(grid.x[i] - a, grid.y[j] - b) - size, over));
    const [k, l] = [half[0] + 1.4, half[1] + 1.4]; // what shows: the green and the wall round it
    const from = (g, v) => g.x.findIndex((it) => it > -v);
    const to = (g, v) => g.x.findLastIndex((it) => it < v) + 1;
    table.crop = { i0: from(grid.gx, k), i1: to(grid.gx, k), j0: from(grid.gy, l), j1: to(grid.gy, l) };
    this.strokes = 0;
    this.#place(tee);
    this.event = null;
  }
  #place(at) {
    this.ball = at;
    this.phase = "lie";
    this.since = 0;
    this.table.throwIn({ x: at[0], y: at[1], sigma: this.params.width });
    this.curve = [];
  }
  #go([kx, ky]) {
    this.table.throwIn({ x: this.ball[0], y: this.ball[1], kx, ky, sigma: this.params.width });
    Object.assign(this, { phase: "roll", since: 0, steps: 0, curve: [0], event: null });
  }
  /** A putt by hand. The first one takes the ball back to the tee and starts the count. */
  putt(kx, ky) {
    if (this.phase === "roll" && !this.show) return;
    if (this.show || this.phase === "in") {
      this.#open();
      this.show = false;
    }
    this.strokes++;
    this.#go([kx, ky]);
  }
  /** Looks for the ball, before its time if asked to. */
  look() {
    if (this.phase !== "roll") return;
    const { table, random, show } = this;
    const chance = table.lost;
    const at = table.find(GREEN.blur, random);
    this.since = 0;
    if (at) {
      this.event = { kind: "lies", chance, at: this.#free([at.x, at.y]) };
      this.phase = "found";
      if (!show) this.ball = this.event.at;
      return;
    }
    this.event = { kind: "in", chance };
    this.phase = "in";
    if (!show) this.card = { ...this.card, [this.params.hole]: this.strokes };
  }
  /** The nearest place where the ball can lie: not in a wall. */
  #free([x, y]) {
    const { grid, V } = this.table;
    let best = [Infinity, this.ball];
    for (let i = 0, q = 0; i < grid.nx; i++) {
      for (let j = 0; j < grid.ny; j++, q++) {
        if (V[q] > 5 || abs(grid.x[i]) > GREEN.half[0] - 1 || abs(grid.y[j]) > GREEN.half[1] - 1) continue;
        const d = hypot(grid.x[i] - x, grid.y[j] - y);
        if (d < best[0]) best = [d, [grid.x[i], grid.y[j]]];
      }
    }
    return best[1];
  }
  advance(by) {
    this.t += by;
    for (let left = by; left > 1e-9;) {
      if (this.phase === "lie" || (this.phase === "in" && !this.show)) return;
      const whole = this.phase === "roll" ? GREEN.run / GREEN.pace : REST;
      const go = min(left, whole - this.since);
      this.since += go;
      left -= go;
      if (this.phase === "roll") {
        const to = count(this.since * GREEN.pace, GREEN.dt);
        while (this.steps < to) {
          const next = min(10 - (this.steps % 10), to - this.steps);
          this.table.advance(next);
          this.steps += next;
          if (this.steps % 10 === 0) this.curve.push(this.table.lost);
        }
      }
      if (this.since < whole - 1e-9) continue;
      if (this.phase === "roll") this.look();
      else if (this.show) {
        this.#open();
        this.#go(this.hole.putt);
      } else this.#place(this.ball);
    }
  }
  set(params, changed) {
    this.params = params;
    if (changed.includes("hole") || changed.includes("cup") || this.show) {
      this.#open();
      if (this.show) this.#go(this.hole.putt);
    } else if (this.phase === "lie") this.#place(this.ball);
    return true;
  }
  /** Another go at this hole. */
  again() {
    this.show = false;
    const { [this.params.hole]: gone, ...card } = this.card;
    this.card = card;
    this.#open();
  }
  frame() {
    const { table, phase, ball, event, strokes, card, show, curve } = this;
    const { grid: { x, y, nx, ny, dx, dy }, crop, extent, version, V, lost } = table;
    const data = table.texture();
    let peak = 0;
    for (let q = 0; q < data.length; q += 2) peak = max(peak, data[q] ** 2 + data[q + 1] ** 2);
    return {
      grid: { x, y, nx, ny, dx, dy }, crop, extent, data, V: Float32Array.from(V), version, peak: Math.sqrt(peak),
      phase, ball, event, strokes, card, show, holed: phase === "roll" ? lost : event?.chance ?? 0, curve: curve.slice(), since: this.since, spare: [data],
    };
  }
}

// --- hands and picture --------------------------------------------------------------------------------------------------------------
/** The ball is putted towards the pointer: the further away, the harder. */
const from = ({ show, phase, ball }, { hole }) => (show || phase === "in" ? holeOf(hole).tee : ball);
const ready = ({ show, phase }) => show || phase !== "roll";
const hand = {
  down(p, state, view) {
    const on = lay(state.frame.extent, state);
    if (!on.inside(p.x, p.y) || !ready(state.frame)) return false;
    return this.move(p, state, view, true);
  },
  move(p, { frame, params, keep, ...state }, view, start = false) {
    if (!keep.draft && !start) return true;
    keep.draft = { from: from(frame, params), to: clampTo(frame.extent, lay(frame.extent, state).find(p.x, p.y)) };
    return true;
  },
  up(p, { params, keep }, view) {
    const { draft } = keep;
    keep.draft = null;
    if (!draft) return true;
    const { kx, ky } = pulled(draft, params.width);
    if (kx || ky) {
      view.act("putt", kx, ky);
      view.play();
    }
    return true;
  },
  cancel(p, { keep }) {
    keep.draft = null;
    return true;
  },
  leave(p, { keep }) {
    keep.draft = null;
    return true;
  },
  keys: { " ": "Putt" },
  /** Arrow keys move the far end of the line, Enter putts. */
  key(key, { frame, params, keep, ...state }, view) {
    const step = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, 1], ArrowDown: [0, -1] }[key];
    if (step && ready(frame)) {
      const start = from(frame, params);
      const { to } = keep.draft ?? { to: start };
      const [a, b] = lay(frame.extent, state).turned ? [step[1], -step[0]] : step;
      keep.draft = { from: start, to: clampTo(frame.extent, [to[0] + 0.7 * a, to[1] + 0.7 * b]) };
      return true;
    }
    if (key === "Escape") return this.cancel(null, { keep });
    if ((key !== "Enter" && key !== " ") || !keep.draft) return false;
    return this.up(null, { params, keep }, view);
  },
};

function draw(c, state) {
  const { frame, params, theme, keep } = state;
  const { phase, event, holed, since } = frame;
  const on = lay(frame.extent, state);
  const seen = phase === "found" || phase === "in" ? 0.5 : 1;
  drawTable(c, { ...frame, on, theme, keep, gain: 9 * seen * min(max(0.16 / max(frame.peak, 1e-3), 0.6), 2.4), tallest: 22 });
  const [x, y] = on.put(...holeOf(params.hole).cup);
  const r = params.cup * on.k;
  disc(c, x, y, r, theme.veil(0.1 + 0.6 * Math.sqrt(holed)), theme.strong, 2);
  polyline(c, [[x, y], [x, y - 3.4 * on.k]], theme.strong, 1.5);
  c.beginPath();
  c.moveTo(x, y - 3.4 * on.k);
  c.lineTo(x + 1.5 * on.k, y - 2.85 * on.k);
  c.lineTo(x, y - 2.3 * on.k);
  c.closePath();
  c.fillStyle = theme.strong;
  c.fill();
  if (phase === "roll") label(c, on, theme, percent(holed), x, y + r + 17);
  if (phase === "in") {
    disc(c, x, y, r * (1.2 + 2 * min(since, 1)), null, theme.veil(max(1 - since, 0.25)), 2);
    label(c, on, theme, "In the cup", x, y + r + 17);
  }
  const lie = phase === "found" ? event.at : phase === "lie" ? frame.ball : null;
  if (lie) {
    const [u, v] = on.put(...lie);
    disc(c, u, v, 0.45 * on.k, theme.strong);
    if (phase === "found") {
      disc(c, u, v, on.k * (0.6 + 2 * min(since, 1)), null, theme.veil(max(0.9 - since, 0)), 2);
      label(c, on, theme, "Found here", u, v - on.k - 8);
    }
  }
  if (keep.draft) aim(c, on, theme, keep.draft, params.width);
}

/** The card, and under it how the chance of being in the cup has grown. */
function sheet(c, { frame, params, theme, w, h }) {
  const top = 46;
  const wide = (w - 1) / HOLES.length;
  c.textAlign = "center";
  HOLES.forEach(({ par }, i) => {
    const x = 0.5 + i * wide;
    if (i + 1 === params.hole) {
      c.fillStyle = theme.veil(0.12);
      c.fillRect(x, 0.5, wide, top - 4);
    }
    c.strokeStyle = theme.rule;
    c.lineWidth = 1;
    c.strokeRect(x, 0.5, wide, top - 4);
    c.fillStyle = theme.soft;
    c.fillText(`par ${par}`, x + wide / 2, 16);
    c.fillStyle = theme.ink;
    const done = frame.card[i + 1];
    c.fillText(done ? String(done) : i + 1 === params.hole && frame.strokes ? `${frame.strokes}…` : "–", x + wide / 2, 35);
  });
  const [y0, y1] = [top + 8, h - 2];
  polyline(c, [[0, y1], [w, y1]], theme.rule, 1);
  const n = GREEN.run / GREEN.dt / 10;
  const at = (v, i) => [(i / n) * w, y1 - v * (y1 - y0)];
  polyline(c, [[0, y0], [w, y0]], theme.line, 1, [3, 4]);
  if (frame.curve.length > 1) {
    polyline(c, frame.curve.map(at), theme.strong, 2);
    const [x, y] = at(frame.curve.at(-1), frame.curve.length - 1);
    disc(c, x, y, 4, theme.strong);
  }
}

const against = (strokes, par) => (strokes === 1 ? "A hole in one!" : ["Two under par.", "One under par.", "Par.", "One over par."][strokes - par + 2] ?? (strokes < par ? "Far under par." : `${strokes - par} over par.`));
export default define({
  name: "golf",
  title: "Quantum mini golf",
  tab: "Mini golf",
  shape: "full",
  kind: "games",
  line: "Putt a wave over hills and through thin walls, then see whether it is in the cup.",
  thumb: { from: 0, to: 6.4, seconds: 6, width: 520, params: { hole: 5 } },
  params: {
    hole: choice("Hole", HOLES.map(({ name }, i) => [i + 1, name]), 1),
    width: range("Width of the ball", [0.8, 3, 0.1], 1.8, { as: "width", text: (v) => v.toFixed(1) }),
    cup: range("Radius of the cup", [0.8, 3, 0.1], GREEN.cup, { advanced: true, text: (v) => v.toFixed(1), note: "With another cup the hole starts over." }),
  },
  clock: { unit: "s", step: 0.25, most: 0.1, pace: () => 1 },
  still: 3,
  heavy: true,
  simulate: (params, { random }) => new Golf(params, { random }),
  readings: ({ strokes, holed, card }) => ({ strokes, holed, done: Object.keys(card).length, total: Object.values(card).reduce((s, v) => s + v, 0) }),
  again: { label: "Back to the tee", act: "again", play: false },
  buttons: [
    { label: "Look now", act: "look", off: ({ phase, show }) => phase !== "roll" || show },
    { label: "Next hole", set: ({ hole }) => ({ hole: (hole % HOLES.length) + 1 }) },
  ],
  pictures: {
    stage: canvas(draw, {
      hand,
      hint: "Press and pull towards where the ball should go.",
      label: "A mini golf green from above, with a wave rolling towards the cup. Press and pull: the ball is putted from where it lies towards your pointer. With the keyboard, arrow keys aim and Enter putts.",
    }),
    chart: canvas(sheet, { label: "The score card, and how the chance that the ball is in the cup has grown during this putt" }),
  },
  sound: {
    says: "A tap for each putt. Three rising notes if the ball turns out to be in the cup, and one low knock if it is found on the green, on the side where it lies.",
    hear: ({ frame }, { frame: was }) => {
      // A putt can also cut the show's own short, and then it rolls before and after.
      const putt = frame.phase === "roll" && (was.phase !== "roll" || frame.strokes > was.strokes);
      if (frame.phase === was.phase && !putt) return [];
      if (putt) return [{ body: "knock", pitch: 620, seconds: 0.12, loud: 0.3 }];
      if (frame.phase === "in") return inTurn([523, 659, 1047], { loud: 0.2, seconds: 0.6 });
      return frame.phase === "found" ? [{ body: "knock", pitch: 196, seconds: 0.35, loud: 0.34, side: (0.8 * frame.event.at[0]) / GREEN.half[0] }] : [];
    },
  },
  words: [
    "Press on the green and pull: a line runs from the ball to your pointer, and the longer it is, the harder the putt. Let go to putt.",
    STORY,
    "The cup soaks up whatever reaches it, and its number is the chance that the ball has dropped in. After five seconds somebody looks. You can also ask sooner.",
  ],
  tell: ({ show, phase, strokes, event, holed, card }, { hole }) => {
    const { name, par } = holeOf(hole);
    const done = Object.values(card);
    const over = Object.entries(card).reduce((s, [i, v]) => s + v - holeOf(i).par, 0);
    const extra = { 4: " Even the hardest putt has less energy than this wall is high, but the wall is thin.", 5: " It goes through both doors, and the cup is where the two waves agree." }[hole] ?? "";
    return {
      story: show
        ? `This is a show putt. Pull on the green to start for real.${extra}`
        : phase === "lie"
          ? `${name}, par ${par}.${strokes ? ` The ball lies where it was found. This will be stroke ${strokes + 1}.` : extra}`
          : phase === "roll"
            ? `Stroke ${strokes}. The ball is everywhere the wave is.`
            : phase === "in"
              ? `In the cup, with ${strokes === 1 ? "one stroke" : `${strokes} strokes`}. ${against(strokes, par)} The chance of it this time was ${percent(event.chance)}.`
              : `Not in the cup. The chance was ${percent(event.chance)}, and the ball turned up elsewhere.`,
      figure: [percent(holed), phase === "roll" ? "chance that it is in the cup" : "chance on this putt"],
      key: "Line: the chance that the ball is in the cup, over the five seconds of a putt.",
      rows: [
        ["Hole", `${hole} of ${HOLES.length}, par ${par}`],
        ["Strokes on this hole", show ? "–" : String(strokes)],
        ["Round so far", done.length ? `${done.reduce((s, v) => s + v, 0)}, ${over === 0 ? "level with par" : `${abs(over)} ${over > 0 ? "over" : "under"} par`}` : "–"],
      ],
    };
  },
  leavesOut: "One particle without spin, slow against light, on a green without friction. Nothing disturbs it but the cup and the look that finds it between putts.",
  notes: [
    ["What is computed", "The Schrödinger equation in two dimensions on 32,768 points, with ħ and the mass set to 1. Walls and hills are its potential. Nothing rubs the ball, so it never slows down, and the wall round the green sends all of it back."],
    COLOUR,
    ["The cup", "The cup is a detector: a round spot of radius 1.4, unless you change it, that absorbs the wave. What it has absorbed by the end is the chance that the ball is in it. Nobody reads it before the end, which changes no chance."],
    ["Finding the ball", "If the cup is empty, the ball is found at one place, drawn from what is left of |ψ|², to within 0.6 units. The game then holds it still there, as a fresh wave of the width you chose. A real particle would need to be caught and cooled first."],
    ["Width of the ball", "A narrow ball has a wide spread of momentum, so it runs apart faster. A wide one keeps together longer but fits through less."],
  ],
});
