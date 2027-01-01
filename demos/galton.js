// The quantum Galton board: at every peg a wave goes both ways, and where its parts meet again they interfere. Watch which way it goes
// at some of the pegs, and the bell curve of an ordinary Galton board comes back.

import { STORY, choice, define, range } from "./kit/define.js";
import { count as grouped, percent, pixels, polyline, signed } from "./kit/draw.js";
import { scale } from "./kit/effects.js";
import { HUES, hues, level } from "./kit/plain.js";
import { canvas } from "./kit/pictures.js";

const { atan2, cos, exp, floor, max, min, round, sin, sqrt, PI } = Math;

// --- the walk ------------------------------------------------------------------------------------------------------------------------
/**
 * A walk down `rows` rows of pegs, each a half-silvered mirror: what comes in from either side goes on with amplitude 1/√2 and is
 * turned back with i/√2, or √T and i√(1 − T) where the share `straight` = T that goes on is not a half. Row n has the pegs 0 to n. A way between two pegs is numbered 2j for the one that arrives at peg (or bin) j
 * going left, and 2j + 1 for the one that arrives there going right. `way` in gives the two amplitudes at the first peg.
 *
 * `watched` is the chance, at each row, that something notes which way the ball went. That multiplies what the density matrix has
 * between two different ways by 1 − watched, which is done exactly, for all balls at once.
 *
 * `rough(row)` gives the phase that each way out of a row picks up, for a board whose pegs are not all alike.
 *
 * Gives for each stage, from the way in to the bins, the chances `p` of all ways and `a`, the amplitude of the part that nobody
 * ever noted, whose size falls as (1 − watched)^{n/2}.
 */
export function walk({ rows, watched, way, straight = 0.5, rough = null }) {
  const [on, back] = straight === 0.5 ? [Math.SQRT1_2, Math.SQRT1_2] : [sqrt(straight), sqrt(1 - straight)];
  let size = 2;
  // The density matrix ρ = |a⟩⟨a|, row by row, as real and imaginary parts.
  let re = new Float64Array(4);
  let im = new Float64Array(4);
  let a = way.map(([x, y]) => [x, y]);
  for (let i = 0; i < 2; i++) {
    for (let j = 0; j < 2; j++) {
      re[2 * i + j] = a[i][0] * a[j][0] + a[i][1] * a[j][1];
      im[2 * i + j] = a[i][1] * a[j][0] - a[i][0] * a[j][1];
    }
  }
  const stages = [];
  const note = () => stages.push({ p: Float64Array.from({ length: size }, (_, i) => re[i * size + i]), a: a.map((z) => [...z]) });
  note();
  /** One row of pegs on a list of `n` complex numbers, `step` apart: from ways into pegs to ways out of them. `sign` −1 conjugates. */
  const split = (ar, ai, from, step, n, br, bi, to, out, sign) => {
    for (let j = 0; j < n / 2; j++) {
      const [l, r] = [from + 2 * j * step, from + (2 * j + 1) * step];
      const [left, right] = [to + 2 * j * out, to + (2 * j + 3) * out]; // to peg j going left, and to peg j + 1 going right
      br[left] = on * ar[l] - sign * back * ai[r];
      bi[left] = on * ai[l] + sign * back * ar[r];
      br[right] = on * ar[r] - sign * back * ai[l];
      bi[right] = on * ai[r] + sign * back * ar[l];
    }
  };
  for (let row = 0; row < rows; row++) {
    const next = size + 2;
    const [r1, i1] = [new Float64Array(next * size), new Float64Array(next * size)];
    for (let j = 0; j < size; j++) split(re, im, j, size, size, r1, i1, j, size, 1); // U ρ
    const [r2, i2] = [new Float64Array(next * next), new Float64Array(next * next)];
    for (let i = 0; i < next; i++) split(r1, i1, i * size, 1, size, r2, i2, i * next, 1, -1); // (U ρ) U†
    const kept = 1 - watched;
    for (let i = 0; i < next; i++) for (let j = 0; j < next; j++) if (i !== j) (r2[i * next + j] *= kept), (i2[i * next + j] *= kept);
    const [ar, ai] = [0, 1].map((k) => Float64Array.from(a, (z) => z[k]));
    const [br, bi] = [new Float64Array(next), new Float64Array(next)];
    split(ar, ai, 0, 1, size, br, bi, 0, 1, 1);
    a = Array.from(br, (v, i) => [v * sqrt(kept), bi[i] * sqrt(kept)]);
    if (rough) {
      const turns = Array.from(rough(row), (f) => [cos(f), sin(f)]);
      a = a.map(([x, y], i) => [x * turns[i][0] - y * turns[i][1], x * turns[i][1] + y * turns[i][0]]);
      for (let i = 0; i < next; i++) {
        for (let j = 0; j < next; j++) {
          const [c, s] = [turns[i][0] * turns[j][0] + turns[i][1] * turns[j][1], turns[i][1] * turns[j][0] - turns[i][0] * turns[j][1]];
          const q = i * next + j;
          [r2[q], i2[q]] = [r2[q] * c - i2[q] * s, r2[q] * s + i2[q] * c];
        }
      }
    }
    [re, im, size] = [r2, i2, next];
    note();
  }
  return stages;
}
/** The chance of each bin: from a wave that comes in from either side of it. */
export const bins = ({ p }) => Array.from({ length: p.length / 2 }, (_, j) => p[2 * j] + p[2 * j + 1]);
/** What an ordinary board gives: n choose k over 2ⁿ. */
export function binomial(n) {
  let row = [1];
  for (let i = 0; i < n; i++) row = Array.from({ length: row.length + 1 }, (_, k) => ((row[k - 1] ?? 0) + (row[k] ?? 0)) / 2);
  return row;
}
export const spread = (p) => {
  const mean = p.reduce((s, v, k) => s + v * k, 0);
  return sqrt(p.reduce((s, v, k) => s + v * (k - mean) ** 2, 0));
};
const wayIn = ({ from, phase }) => {
  const h = Math.SQRT1_2;
  const a = (phase * PI) / 180;
  return from === "one" ? [[0, 0], [1, 0]] : [[h, 0], [h * cos(a), h * sin(a)]];
};

/**
 * Phases for a rough board, of at most ±`most`. With `column` all the pegs that stand above one another have the same, so a wave meets it
 * again on its way down and is caught (Anderson localisation). Otherwise each peg has its own, and the wave forgets its phase.
 */
export function roughness({ rows, most, column, random }) {
  const wide = 2 * rows + 1; // columns, half a peg apart
  const pick = () => most * (2 * random() - 1);
  const same = Array.from({ length: wide }, pick);
  const table = Array.from({ length: rows }, (_, row) => Array.from({ length: row + 2 }, (_, j) => (column ? same[2 * j - row - 1 + rows] : pick())));
  return (row) => table[row].flatMap((f) => [f, f]);
}

/** Balls dropped down the board, `rate` in every drop. The clock counts drops. */
export const LANDS = 0.86; // the share of a drop after which its balls are in the bins
export class Board {
  t = 0;
  end = Infinity;
  constructor(params, { random }) {
    this.random = random;
    this.params = params;
    const board = { rows: params.rows, way: wayIn(params), straight: params.straight / 100 };
    const rough = params.rough ? roughness({ rows: params.rows, most: (params.rough / 100) * PI, column: params.along !== "none", random }) : null;
    this.stages = walk({ ...board, watched: params.watched / 100, rough });
    // What a ball gives that goes one way at each peg. With pegs that do not let half of it on, its next way depends on its last.
    this.bell = params.straight === 50 ? binomial(params.rows) : bins(walk({ ...board, watched: 1 }).at(-1));
    this.odds = bins(this.stages.at(-1));
    this.clear();
  }
  clear() {
    this.t = 0;
    this.drops = 0;
    this.n = 0;
    this.piles = new Array(this.odds.length).fill(0);
    this.last = null;
  }
  advance(by) {
    this.t += by;
    for (const to = floor(this.t + 1 - LANDS + 1e-9); this.drops < to; this.drops++) {
      for (let i = 0; i < this.params.rate; i++) {
        let u = this.random();
        let k = 0;
        while (k < this.odds.length - 1 && (u -= this.odds[k]) >= 0) k++;
        this.piles[k]++;
        this.last = k;
      }
      this.n += this.params.rate;
    }
  }
  set(params, changed) {
    this.params = params;
    return changed.every((k) => k === "rate"); // from the next drop on
  }
  frame() {
    const { stages, odds, piles, n, last } = this;
    return { stages, odds, piles: [...piles], n, last, bell: this.bell };
  }
}

// --- the picture -----------------------------------------------------------------------------------------------------------------------
const FINE = 18; // points of the field to one row
const WAVES = 1.25; // turns of phase on the way from one row to the next
const WIDE = 0.15; // of a beam, in units of the rows' distance
const ABOVE = 0.9; // how much of the way in shows above the first peg

/** The light on the board, as amounts of what still has a phase (re, im) and of all there is, on a grid of FINE points to a row. */
function field(stages, stretch) {
  const rows = stages.length - 1;
  // Rows are at heights 0, 1, 2 …, peg j of row n at (j − n/2)·stretch.
  const reach = (rows / 2 + 1) * stretch;
  const [W, H] = [round(2 * reach * FINE), round((rows + ABOVE + 0.95) * FINE)];
  const out = { W, H, reach, re: new Float32Array(W * H), im: new Float32Array(W * H), all: new Float32Array(W * H) };
  const long = sqrt(1 + stretch * stretch / 4);
  const box = 3.2 * WIDE * long;
  stages.forEach(({ p, a }, n) => {
    for (let i = 0; i < p.length; i++) {
      if (p[i] < 1e-7) continue;
      const j = i >> 1;
      const right = i & 1;
      const x1 = (j - n / 2) * stretch; // arrives here, at height n, from half a peg to the other side
      const x0 = x1 + ((right ? -1 : 1) * stretch) / 2;
      const [size, phase] = [Math.hypot(...a[i]), atan2(a[i][1], a[i][0])];
      const rest = max(p[i] - size * size, 0);
      for (let row = max(round((n - 1 + ABOVE) * FINE), 0); row < min(round((n + ABOVE) * FINE), H); row++) {
        const s = row / FINE - ABOVE - (n - 1); // from 0 at the peg above to 1
        const mid = x0 + (x1 - x0) * s;
        for (let col = max(floor((mid - box + reach) * FINE), 0); col <= min((mid + box + reach) * FINE, W - 1); col++) {
          const d = (col / FINE - reach - mid) / long;
          const g = exp(-(d * d) / (4 * WIDE * WIDE));
          // Along the beam the phase runs, and it has the walk's own phase where it arrives.
          const turn = phase + 2 * PI * WAVES * (s - 1);
          const q = row * W + col;
          out.re[q] += size * g * cos(turn);
          out.im[q] += size * g * sin(turn);
          out.all[q] += rest * g * g;
        }
      }
    }
  });
  return out;
}

function draw(c, state) {
  const { frame, params, theme, w, h, t, room, keep } = state;
  const { stages, odds, piles, n, bell, last } = frame;
  const rows = stages.length - 1;
  const [top, bottom] = [10, h - (room ? room + 16 : 10)];
  const tall = max((bottom - top) * 0.3, 50); // the bins
  const down = (bottom - top - tall - 6) / (rows + ABOVE + 0.95);
  const across = min((w - 24) / (rows + 2), down * 2.4);
  const stretch = across / down;
  const key = [rows, params.watched, params.from, params.phase, stretch.toFixed(2)].join();
  // Another board is another set of stages, also where only its pegs differ.
  if (keep.key !== key || keep.stages !== stages) Object.assign(keep, { key, stages, light: field(stages, round(stretch * 100) / 100) });
  const { light: { W, H, reach, re, im, all } } = keep;
  // Each drop is a pulse that runs down the board over a faint picture of the whole way.
  const share = (t % 1) / LANDS;
  const at = share * (rows + 2.4) - 0.9;
  const turn = HUES / (2 * PI);
  const width = 2 * reach * down;
  pixels(c, {
    width: W, height: H, at: [w / 2 - width / 2, top, width, (H / FINE) * down], keep: (keep.sheet ??= {}),
    fill: (data) => {
      for (let row = 0, q = 0; row < H; row++) {
        const y = row / FINE - ABOVE;
        const pulse = 0.22 + 2 * exp(-((y - at) ** 2) / 1.6);
        for (let col = 0; col < W; col++, q++) {
          const own = re[q] * re[q] + im[q] * im[q];
          const whole = own + all[q];
          const p = 4 * q;
          const shown = whole < 1e-9 ? 0 : 1 - exp(-4.2 * pulse * sqrt(whole));
          const part = whole < 1e-9 ? 0 : own / whole; // what is left of the phase is what there is of colour
          const hue = 3 * ((round(atan2(im[q], re[q]) * turn) + HUES) % HUES);
          for (let k = 0; k < 3; k++) {
            const tint = (theme.light ? 0.88 : 1) * (part * hues[hue + k] + (1 - part) * (theme.light ? 0.22 : 0.42));
            data[p + k] = level(theme.ground[k] * (1 - shown) + tint * shown);
          }
          data[p + 3] = 255;
        }
      }
    },
  });
  const x = (j, row) => w / 2 + (j - row / 2) * across;
  const y = (row) => top + (row + ABOVE) * down;
  c.fillStyle = theme.ink;
  for (let row = 0; row < rows; row++) {
    for (let j = 0; j <= row; j++) {
      c.beginPath();
      c.arc(x(j, row), y(row), max(min(down * 0.11, 4), 1.6), 0, 2 * PI);
      c.fill();
    }
  }

  // The bins, scaled to the tallest thing in them.
  const floor_ = bottom;
  const most = max(...odds, ...bell, ...piles.map((v) => v / max(n, 1)), 0.05) * 1.08;
  const up = (v) => floor_ - (v / most) * (tall - 4);
  const bar = across * 0.78;
  odds.forEach((_, k) => {
    const v = n ? piles[k] / n : 0;
    const fresh = last === k && share > 1 && params.rate === 1;
    c.fillStyle = fresh ? theme.strong : theme.bar;
    c.fillRect(x(k, rows) - bar / 2, up(v), bar, floor_ - up(v));
  });
  polyline(c, [[x(-0.6, rows), floor_], [x(rows + 0.6, rows), floor_]], theme.rule, 1);
  const curve = (p) => p.map((v, k) => [x(k, rows), up(v)]);
  polyline(c, curve(bell), theme.soft, 1.5, [5, 5]);
  polyline(c, curve(odds), theme.strong, 2);
}

const degrees = (v) => `${round(v)}°`;
export default define({
  name: "galton",
  title: "Quantum Galton board",
  tab: "Galton board",
  shape: "tall",
  kind: "games",
  line: "A wave goes both ways at every peg. Watch it on the way down, and the bell curve returns.",
  thumb: { from: 0, to: 4, seconds: 7, fade: 0, params: { rate: 1000 } },
  params: {
    watched: range("Watched at each row", [0, 100, 1], 0, { text: (v) => `${round(v)}%` }),
    from: choice("Dropped in", [["both", "From both sides at once"], ["one", "From one side"]], "both"),
    phase: range("Phase between the two sides", [0, 360, 5], 0, { text: degrees, off: ({ from }) => from === "one" }),
    rows: range("Rows of pegs", [2, 20, 1], 12, { text: (v) => String(round(v)) }),
    rate: choice("Balls in each drop", [[1, "1"], [10, "10"], [100, "100"], [1000, "1,000"]], 10),
    straight: range("A peg lets straight on", [5, 95, 1], 50, {
      advanced: true, text: (v) => `${round(v)}%`, note: "The rest is turned back. The dashed line is then for a ball that goes one way at each peg, with these chances.",
    }),
    rough: range("Pegs that differ", [0, 100, 1], 0, {
      advanced: true, text: (v) => (v ? `by up to ±${round(1.8 * v)}°` : "not at all"), note: "Each peg adds a phase of its own, drawn at random when the board is made. Another sample is another board.",
    }),
    along: choice("Which of them are alike", [["column", "Those above one another"], ["none", "None"]], "column", {
      advanced: true, when: ({ rough }) => rough > 0, note: "Where a wave meets the same phase again further down, its ways back interfere and it stays near the middle. This is Anderson localisation, which holds electrons still in a dirty metal.",
    }),
  },
  clock: { unit: "drops", step: 0.1, pace: () => 1 / 2.6 },
  still: 3.55,
  print: 40.55,
  backends: ["js"], // none of its work is the library's
  simulate: (params, { random }) => new Board({ ...params, rows: round(params.rows) }, { random }),
  readings: ({ odds, bell, n }) => ({ n, spread: spread(odds), bell: spread(bell) }),
  again: { label: "Empty the bins", act: "clear", play: false },
  presets: { "Nobody watches": { watched: 0 }, "Watched a little": { watched: 15 }, "Always watched": { watched: 100 }, "Caught by dirt": { watched: 0, rough: 100, along: "column", rows: 20, from: "both" } },
  pictures: {
    stage: canvas(draw, {
      label: "A triangle of pegs with beams of light between them, coloured by phase, and bins below. Bars count the balls in each bin. A line gives the chances they are drawn from, and a dashed line the bell curve of an ordinary board.",
    }),
  },
  sound: {
    says: "When a drop lands, its bins sound from left to right, low to high, each as loud as the balls it got. A bell curve sounds in the middle, and the quantum walk at both ends. On the way down there is a tick at each row where something may be watching, louder the closer it watches, and none if nobody does.",
    hear: ({ frame: { piles, stages }, params, t }, was) => {
      const out = [];
      const rows = stages.length - 1;
      for (let drop = floor(was.t); drop <= t; drop++) {
        const now = (at) => at > was.t && at <= t;
        for (let row = 0; params.watched && row < rows; row++) {
          const at = drop + (LANDS * (row + 0.9)) / (rows + 2.4);
          if (now(at)) out.push({ body: "tick", pitch: 1900, seconds: 0.03, loud: 0.25 * sqrt(params.watched / 100), t: at });
        }
        const fell = piles.map((n, k) => n - (was.frame.piles[k] ?? 0));
        const most = max(...fell);
        if (!now(drop + LANDS) || most <= 0) continue;
        fell.forEach((n, k) => n > 0.03 * most && out.push({ pitch: scale(round((k * 14) / rows)), seconds: 0.7, loud: 0.16 * sqrt(n / most), side: (1.6 * k) / rows - 0.8, t: drop + LANDS, after: (0.45 * k) / rows }));
      }
      return out;
    },
  },
  words: [
    "An ordinary Galton board drops balls through rows of pegs. Each peg sends a ball left or right at random, and the bins fill up in a bell curve. Here every peg is a half-silvered mirror, and one ball takes both ways.",
    STORY,
    "Bars: the balls so far. Line: the chances they are drawn from. Dashed: the bell curve.",
  ],
  tell: ({ odds, bell, n }, { watched, from, phase, straight }) => {
    const [own, plain] = [spread(odds), spread(bell)];
    return {
      story: watched === 0
        ? from === "both" && phase === 90 && straight === 50
          ? "At this phase the two sides cancel in one direction, right at the first peg. The whole wave starts out to one side."
          : `Nobody watches, so the ways to each bin add up like waves. ${odds.every((v, k) => Math.abs(v - bell[k]) < 1e-9) ? "But on so short a board no two of them meet with different phases, and the balls land as on an ordinary one. Add a row."
            : `In some bins they cancel, and ${own > 1.25 * plain && straight === 50 ? "most balls end up far out" : `the balls end up ${own > plain ? "further out" : "closer together"} than on an ordinary board with pegs like these`}.`}`
        : watched >= 100
          ? `At every row something notes which way the ball went. ${odds.every((v, k) => Math.abs(v - bell[k]) < 1e-9) ? "The ways to a bin can no longer cancel, their chances just add up, and out comes the bell curve."
            : "Below the first peg the ways to a bin can no longer cancel. But at that peg the two sides meet before anything is noted, and send more balls to one side. So the curve is not quite the bell."}`
          : "Now and then something notes which way the ball went. What was noted loses its phase, shown here as its colour, and the two peaks sink towards the bell curve.",
      figure: [own.toFixed(2), "bins: the spread of the balls"],
      rows: [
        ["Spread of the bell curve", plain.toFixed(2)],
        ["Likeliest bin", percent(max(...odds))],
        ["Never watched on the way", percent((1 - watched / 100) ** (bell.length - 1))],
        ["Average bin, from the middle", signed(odds.reduce((s, v, k) => s + v * k, 0) - (odds.length - 1) / 2, 2, "+")],
        ["Balls so far", grouped(n)],
      ],
    };
  },
  leavesOut: "How long a ball takes: every way from one row to the next is equally long, and the pegs lose none. Balls never meet each other.",
  notes: [
    ["What is computed", "The wave between the pegs, exactly: two amplitudes for each peg, for a ball coming from either side. A peg lets a wave straight on with amplitude $1/\\sqrt{2}$ and turns it back with $i/\\sqrt{2}$, unless you change the share that goes straight on. This is called a quantum walk, and labs have built it with light and with atoms."],
    ["Watching", "At each row, with the chance you set, something records which way the ball went. The code works that out for all balls at once with a density matrix, so nothing about it is a rough average. Whether anybody reads the record makes no difference."],
    ["Colour", "Colour is the phase of the part of the wave that has never been recorded on its way. The rest is grey. The beams are drawn with a width and a wavelength that suit the eye. Only their strength and phase at each peg are computed."],
    ["Spread", "The bell curve spreads as the square root of the number of rows. The quantum walk spreads in step with the number itself, so with more rows it gets ever further ahead."],
  ],
});
