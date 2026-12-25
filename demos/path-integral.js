// The path integral of a free particle: every path adds an arrow whose direction is its action over ħ. Either every path with one kink,
// taken in order from the straight one outwards, through open space or slits, or zigzags with many kinks drawn at random.

import { qm } from "./kit/qm.js";
import { css, phaseColour } from "./kit/colour.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, count, disc, percent, polyline } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";

const REACH = 4; // kinks up to this far from the straight path
const HALF = 1; // time to the kink, and from it to the detector
const SPREAD = 1; // of the random paths' extra action, in ħ, for each two kinks
const LINES = 90; // paths drawn as lines at most
const POINTS = 700; // places kept along the chain of arrows at most

export const slits = ({ paths, separation, width }) => {
  const at = { open: null, one: [0], two: [-separation / 2, separation / 2] }[paths];
  return at && at.map((y) => [y - width / 2, y + width / 2]);
};

/** How far a steady force F bends a path between two of its places that are a time `t` apart, a share s of the way: F/2·τ(τ − t). */
const bow = (force, t) => (s) => (force / 2) * s * (s - 1) * t * t;
/** A path from the source over a kink to the detector as places evenly spaced in time: straight, or bent by a force between the two. */
const legs = (y, detector, force) => {
  if (!force) return [0, y, detector];
  const bent = bow(force, HALF);
  return Array.from({ length: 17 }, (_, i) => (i <= 8 ? (y * i) / 8 + bent(i / 8) : y + ((detector - y) * (i - 8)) / 8 + bent((i - 8) / 8)));
};

/** Every path with one kink, or as many as the slits let through, added from the straight one outwards. */
export class KinkSum {
  t = 0;
  constructor({ paths, hbar, detector: aim, separation, width, lines = LINES, force = 0 }) {
    this.drawn = lines;
    Object.assign(this, { aim, force });
    // A steady force adds F·t·y to the action, and what does not depend on the kink y. That is a free particle with a detector F·t² further down,
    // and one more angle that all arrows share.
    const detector = aim - force * HALF ** 2;
    const common = ((aim ** 2 - detector ** 2) / (2 * HALF) + (force * HALF * aim) / 2 - (force ** 2 * HALF ** 3) / 12) / hbar;
    const turned = ([x, y]) => (force ? [x * Math.cos(common) - y * Math.sin(common), x * Math.sin(common) + y * Math.cos(common)] : [x, y]);
    this.k = qm.paths.kinked({ t1: HALF, t2: HALF, hbar });
    this.openings = slits({ paths, separation, width });
    this.at = this.k.straight(0, detector);
    // Midpoints close enough together that neighbours never differ by more than a tenth of a turn, and that slits hold plenty.
    const ranges = this.openings ?? [[this.at - REACH, this.at + REACH]];
    const fine = Math.min(0.02, (0.6 * hbar) / (2 * REACH), (ranges[0][1] - ranges[0][0]) / 120);
    const each = Math.ceil((ranges[0][1] - ranges[0][0]) / fine);
    const step = (ranges[0][1] - ranges[0][0]) / each;
    this.kinks = ranges.flatMap(([from]) => Array.from({ length: each }, (_, i) => from + (i + 0.5) * step)).sort((p, q) => Math.abs(p - this.at) - Math.abs(q - this.at));
    this.end = this.kinks.length;
    const { re, im } = this.k.arrow(0, Float64Array.from(this.kinks), detector);
    const whole = this.k.whole.kernel(0, detector);
    const unit = Math.hypot(whole.re, whole.im); // everything is told against the propagator of open space
    this.arrows = this.kinks.map((y, i) => turned([(re[i] * step) / unit, (im[i] * step) / unit]));
    const total = ranges.map(([a, b]) => this.k.opening(0, detector, a, b));
    this.goal = turned([total.reduce((s, z) => s + z.re, 0) / unit, total.reduce((s, z) => s + z.im, 0) / unit]);
    this.whole = turned([whole.re / unit, whole.im / unit]);
    // The brightness along the screen, by the closed form.
    this.pattern = this.openings && Array.from({ length: 161 }, (_, i) => {
      const b = -REACH + (i * REACH) / 80;
      const z = this.openings.map(([y0, y1]) => this.k.opening(0, b - force * HALF ** 2, y0, y1));
      return [b, (z.reduce((s, v) => s + v.re, 0) ** 2 + z.reduce((s, v) => s + v.im, 0) ** 2) / unit ** 2];
    });
    // How far the running sum is from the propagator as the kinks reach out.
    this.sums = [[0, 0]];
    for (const [x, y] of this.arrows) this.sums.push([this.sums.at(-1)[0] + x, this.sums.at(-1)[1] + y]);
  }
  advance(by) {
    this.t = Math.min(this.t + by, this.end);
  }
  seek(t) {
    this.t = Math.min(Math.max(t, 0), this.end);
  }
  frame() {
    const n = Math.floor(this.t + 1e-6);
    // The chain runs from the lowest kink so far to the highest, so that neighbours on it are neighbours in space.
    const order = this.kinks.slice(0, n).map((y, i) => [y, i]).sort((a, b) => a[0] - b[0]);
    const group = Math.max(1, Math.ceil(n / POINTS));
    const chain = [[0, 0]];
    let [x, y] = [0, 0];
    order.forEach(([, i], j) => {
      x += this.arrows[i][0];
      y += this.arrows[i][1];
      if ((j + 1) % group === 0 || j === n - 1) chain.push([x, y]);
    });
    const skip = Math.max(1, Math.ceil(n / this.drawn));
    const lines = order.filter((_, j) => j % skip === Math.floor(skip / 2)).map(([at, i]) => ({ points: legs(at, this.aim, this.force), arrow: this.arrows[i] }));
    const every = Math.max(1, Math.floor(this.end / 200));
    return {
      n, end: this.end, lines, chain, sum: this.sums[n], goal: this.goal, whole: this.whole, zone: this.k.zone, straight: legs(this.at, this.aim, this.force),
      edges: [1, -1].map((side) => legs(this.at + side * this.k.zone, this.aim, this.force)),
      openings: this.openings, pattern: this.pattern, brightness: this.goal[0] ** 2 + this.goal[1] ** 2,
      reached: n ? Math.abs(this.kinks[n - 1] - this.at) : 0,
      trace: this.openings ? null : this.sums.filter((_, i) => i % every === 0 && i <= n).map((s, i) => [Math.abs(this.kinks[Math.max(i * every - 1, 0)] - this.at), Math.hypot(...s)]),
    };
  }
}

/** Zigzags with `kinks` free kinks, at random, their extra action spread over a few ħ. The clock counts paths. */
export class RandomPaths {
  constructor({ hbar, detector, kinks, spread = SPREAD, lines = LINES, force = 0 }, { random = Math.random } = {}) {
    Object.assign(this, { hbar, detector, kinks, spread, drawn: lines, random, due: 0, n: 0, sum: [0, 0], chain: [[0, 0]], group: 1, latest: [], trace: [], mark: 1 });
    this.dt = (2 * HALF) / (kinks + 1);
    this.straight = Array.from({ length: kinks + 2 }, (_, j) => (detector * j) / (kinks + 1));
    // Under a steady force the path of least action is a parabola, and the action of every other path exceeds it by as much as without one.
    this.bend = this.straight.map((_, j) => bow(force, 2 * HALF)(j / (kinks + 1)));
    this.least = qm.paths.action({ x: this.straight, dt: this.dt });
    const { re, im } = qm.paths.meanArrow({ kinks, spread });
    this.expected = [re, im];
  }
  get t() {
    return this.due;
  }
  advance(by) {
    this.due += by;
    while (this.n < Math.floor(this.due + 1e-6)) this.#one();
  }
  #one() {
    const step = Math.sqrt(this.hbar * this.spread * this.dt);
    const walk = [0];
    for (let j = 0; j <= this.kinks; j++) {
      const normal = Math.sqrt(-2 * Math.log(1 - this.random())) * Math.cos(2 * Math.PI * this.random());
      walk.push(walk[j] + step * normal);
    }
    const last = walk.at(-1);
    const points = this.straight.map((x, j) => x + walk[j] - (last * j) / (this.kinks + 1));
    const turn = (qm.paths.action({ x: points, dt: this.dt }) - this.least) / this.hbar;
    const arrow = [Math.cos(turn), Math.sin(turn)];
    this.sum = [this.sum[0] + arrow[0], this.sum[1] + arrow[1]];
    this.n++;
    this.latest = [...this.latest.slice(1 - this.drawn), { points: points.map((x, j) => x + this.bend[j]), arrow }];
    if (this.n % this.group === 0) this.chain.push(this.sum);
    if (this.chain.length > POINTS) {
      this.chain = this.chain.filter((_, i) => i % 2 === 0);
      this.group *= 2;
    }
    if (this.n >= this.mark) {
      this.trace.push([this.n, Math.hypot(...this.sum) / this.n]);
      this.mark = Math.max(this.n + 1, Math.ceil(this.n * 1.06));
    }
  }
  frame() {
    const { n, sum, expected, latest, trace } = this;
    const straight = this.straight.map((x, j) => x + this.bend[j]);
    return { n, lines: latest, chain: [...this.chain, sum], sum, expected, trace, straight, mean: Math.hypot(...sum) / Math.max(n, 1), limit: Math.hypot(...expected) };
  }
}

const wild = (p) => p.paths === "wild";
const inSlits = (p) => p.paths === "one" || p.paths === "two";
const two = (v) => (Math.abs(v) < 0.005 ? 0 : v).toFixed(2).replace("-", "−");

export default define({
  name: "path-integral",
  title: "Path integral",
  line: "Every path adds an arrow. Most of them cancel, and what is left is the answer.",
  thumb: { from: 0, to: (p, end) => end, hold: 1 },
  params: {
    paths: choice("Paths", [["open", "One kink"], ["one", "One slit"], ["two", "Two slits"], ["wild", "Many kinks"]], "open"),
    hbar: range("Size of ħ", [0.05, 1, 0.01], 0.3, { text: two }),
    detector: range("Detector", [-3, 3, 0.05], 0.8, { text: two }),
    separation: range("Slit separation", [0.8, 3, 0.05], 1.6, { text: two, off: (p) => p.paths !== "two" }),
    width: range("Slit width", [0.1, 0.8, 0.05], 0.3, { text: two, off: (p) => !inSlits(p) }),
    kinks: range("Kinks in each path", [1, 24, 1], 6, { whole: true, off: (p) => !wild(p) }),
    rate: choice("Paths each second", [[10, "10"], [200, "200"], [3000, "3,000"]], 200, { off: (p) => !wild(p) }),
    lines: range("Paths drawn as lines, at most", [10, 400, 10], LINES, { advanced: true, whole: true, note: "Every path counts in the sum, drawn or not." }),
    spread: range("Extra action of the random paths", [0.1, 3, 0.1], SPREAD, { advanced: true, off: (p) => !wild(p), text: (v) => `${v.toFixed(1)} ħ for each two kinks`, note: "The wilder the paths, the more of their arrows cancel." }),
    force: range("Steady force", [-3, 3, 0.1], 0, { advanced: true, text: (v) => (v ? two(v) : "none"), note: "The path of least action is then a parabola, the way a ball flies, and the arrows line up round that one. Behind slits it moves the whole pattern to one side." }),
  },
  clock: { unit: "paths", step: 1, rest: 2.5, pace: (p, run) => (wild(p) ? p.rate : run.end / 7) },
  still: (p) => (wild(p) ? 600 : 1e6),
  simulate: (p, { random }) => {
    const run = wild(p) ? new RandomPaths(p, { random }) : new KinkSum(p);
    run.set = (now, changed) => (run.drawn = now.lines) && changed.every((k) => k === "rate" || k === "lines" || (k === "spread" && !wild(now)) || (k === "kinks" && !wild(now)) || (k === "separation" && now.paths !== "two") || (k === "width" && !inSlits(now)));
    return run;
  },
  readings: ({ n, sum, goal, brightness, mean, limit }) => ({ n, re: sum[0], im: sum[1], goal: goal ? Math.hypot(...goal) : null, brightness: brightness ?? null, mean: mean ?? null, limit: limit ?? null }),

  pictures: {
    stage: canvas(draw, { label: "Paths from a source to a detector, coloured by phase, and beside them the arrows that they add, laid end to end." }),
    chart: canvas(chart, { label: "What the sum comes to" }),
  },

  words: [STORY, "Each path adds an arrow of one length. Its direction is the path's action divided by ħ, and its colour shows that direction. The arrow from start to end of the chain is the amplitude, and its square is the chance of arriving."],
  tell: (f, p) => {
    const size = Math.hypot(...f.sum);
    if (wild(p)) {
      const noise = 1 / Math.sqrt(Math.max(f.n, 1));
      return {
        story: p.kinks < 5
          ? "With few kinks most random paths stay near the straight one, their arrows nearly agree, and the chain marches off in one direction."
          : p.kinks < 13
            ? "More kinks give each path more ways to add action, so the arrows agree less, and the chain staggers. The average is still there, and it takes more paths to see it."
            : "Now almost every arrow is cancelled by another. What survives is far smaller than the scatter, so the chain looks like a drunkard's walk. This is why nobody computes real-time path integrals by drawing paths at random.",
        figure: [f.n ? f.mean.toFixed(3) : "–", `mean arrow, from ${count(f.n)} paths`],
        key: "White: length of the mean arrow. Dashed: what it tends to. Grey: the scatter you expect from chance alone.",
        rows: [["It tends to", f.limit.toFixed(3)], ["Scatter from chance", noise.toFixed(3)], ["Paths needed to see it at 3 to 1", count(Math.ceil(9 / f.limit ** 2))], ["Zone the arrows agree in", null], ["Brightness here", null]],
      };
    }
    const off = Math.hypot(f.sum[0] - f.whole[0], f.sum[1] - f.whole[1]);
    return {
      story: inSlits(p)
        ? p.paths === "two"
          ? "Only paths through the slits count. Each slit bends its own piece of chain, and whether the two pieces point the same way or fold back on each other decides if the detector sits in a bright or a dark band. The double slit tab shows the same thing as a wave."
          : "Only paths through the slit count. A slit narrower than the zone passes a short, nearly straight piece of the chain, so the light spreads almost evenly. That is diffraction."
        : p.hbar < 0.15
          ? "With a small ħ the arrows spin fast, and all but the paths hugging the straight one cancel. That is the classical limit: the straight path wins because its neighbours agree with it, and not because the others are left out."
          : "Near the straight path the action hardly changes, so the arrows line up and carry the sum. Further out they spin and curl into the two spirals, which add nothing but a wobble.",
      figure: inSlits(p) ? [percent(size * size), "of the brightness without a wall"] : [size.toFixed(3), "of the exact propagator's length"],
      key: inSlits(p) ? "Brightness along the screen, from the closed form. Dot: the detector, from the arrows added so far." : "Length of the sum as the kinks reach further from the straight path. Dashed: the exact propagator.",
      rows: [
        ["Paths added", `${count(f.n)} of ${count(f.end)}`],
        ["Off from the exact propagator by", inSlits(p) ? null : `${(100 * off).toFixed(1)}%`],
        ["Closed form for these slits", inSlits(p) ? percent(f.brightness) : null],
        ["Zone the arrows agree in", `${two(f.zone)} either side`],
      ],
    };
  },
  notes: [
    ["What is added up", "Source and detector are points, 2 units of time apart, for a particle with mass 1. A path runs straight to its kink at half time and straight on. For a free particle the kinks at one moment already give the exact propagator, once all of them are counted. Here they stop 4 units out, and the sum circles the exact value ever closer, with an error that falls as one over the reach."],
    ["A force", "A steady force F can be set among the advanced settings. For it too the kinks at one moment give the exact propagator, if each piece between them is the parabola that a particle takes there. Its size at the detector is that of a free particle: a force moves the pattern and does not blur it."],
    ["Many kinks", "Paths are drawn at random with probability falling as e to the minus extra action over ħ, and each still adds an arrow of length 1. With K kinks and the usual spread the mean arrow has length 2 to the power −K/4, so the number of paths you need doubles with every 2 kinks more."],
    ["The slits", "Motion towards the wall is taken as steady, so all paths cross it at half time. The wall stops every path that misses a slit, and nothing else about it matters. Feynman set the method out in Reviews of Modern Physics 20, 367 (1948)."],
  ],
});

const tint = ([x, y]) => css(phaseColour(x, y));
/** Darker on paper, so that thin coloured lines still show. */
const ink = (arrow, theme) => (theme.light ? css(phaseColour(...arrow), 0.62) : tint(arrow));

function draw(c, { frame, params, w, h, theme, room }) {
  const small = w < 620;
  const stacked = w < 1.2 * h;
  const bottom = h - 24 - room;
  const gutter = small ? 14 : Math.min(44, 0.04 * w);
  const space = stacked ? { x: gutter, y: 22, w: w - 2 * gutter, h: (bottom - 22) * 0.44 } : { x: gutter, y: 26, w: w * 0.5 - gutter, h: bottom - 26 };
  const plane = stacked ? { x: gutter, y: space.y + space.h + 46, w: w - 2 * gutter, h: bottom - space.y - space.h - 34 } : { x: w * 0.54, y: 26, w: w * 0.46 - gutter, h: bottom - 26 };

  // Space upwards, time to the right.
  const y = (v) => space.y + space.h / 2 - (v / (REACH + 0.6)) * (space.h / 2);
  const x = (s) => space.x + 10 + s * (space.w - 20);
  c.save();
  c.beginPath();
  c.rect(space.x, space.y, space.w, space.h);
  c.clip();
  if (!wild(params)) {
    c.fillStyle = theme.veil(0.13);
    c.beginPath();
    const [up, down] = frame.edges.map((points) => points.map((v, j) => [j / (points.length - 1), v]));
    [...up, ...down.reverse()].forEach(([s, v], i) => c[i ? "lineTo" : "moveTo"](x(s), y(v)));
    c.closePath();
    c.fill();
  }
  c.globalAlpha = wild(params) ? 0.55 : 0.75;
  for (const { points, arrow } of frame.lines) polyline(c, points.map((v, j) => [x(j / (points.length - 1)), y(v)]), ink(arrow, theme), 1);
  c.globalAlpha = 1;
  polyline(c, frame.straight.map((v, j) => [x(j / (frame.straight.length - 1)), y(v)]), theme.strong, 2, [6, 5]);
  if (frame.openings) {
    const edges = [-REACH - 1, ...frame.openings.flat(), REACH + 1];
    for (let i = 0; i < edges.length; i += 2) polyline(c, [[x(0.5), y(edges[i])], [x(0.5), y(edges[i + 1])]], theme.soft, 5);
  }
  c.restore();
  disc(c, x(0), y(0), 6, theme.strong);
  disc(c, x(1), y(params.detector), 6, theme.paper, theme.strong, 2.5);
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  const under = space.y + space.h + 14;
  c.fillText("source", space.x, under);
  c.textAlign = "center";
  c.fillText(wild(params) ? "time →" : frame.openings ? "wall" : "kink", x(0.5), under);
  c.textAlign = "right";
  c.fillText("detector", space.x + space.w, under);
  c.textAlign = "left";
  c.fillText(wild(params) ? `The last ${Math.min(frame.n, LINES)} paths` : "Paths, in space and time", space.x, space.y - 9);
  c.fillText("Their arrows, end to end", plane.x, plane.y - 9);

  // The chain of arrows in the complex plane.
  const chain = frame.chain;
  let fit;
  if (wild(params)) {
    const [px, py] = [chain.map((p) => p[0]), chain.map((p) => p[1])];
    const ends = [frame.expected[0] * frame.n, frame.expected[1] * frame.n];
    fit = { x0: Math.min(...px, 0, ends[0]), x1: Math.max(...px, 1, ends[0]), y0: Math.min(...py, 0, ends[1]), y1: Math.max(...py, 1, ends[1]) };
  } else {
    // Centred on the middle of the propagator, and with room for the spirals round both of its ends.
    const [mx, my] = [frame.whole[0] / 2, frame.whole[1] / 2];
    fit = { x0: mx - 0.86, x1: mx + 0.86, y0: my - 0.86, y1: my + 0.86 };
  }
  const scale = Math.min((plane.w - 16) / (fit.x1 - fit.x0), (plane.h - 16) / (fit.y1 - fit.y0));
  // Kinks are added outwards from the middle, so the chain grows at both ends and its middle stays put.
  const from = wild(params) ? [0, 0] : [(frame.whole[0] - frame.sum[0]) / 2, (frame.whole[1] - frame.sum[1]) / 2];
  const at = ([px, py]) => [plane.x + plane.w / 2 + (px + from[0] - (fit.x0 + fit.x1) / 2) * scale, plane.y + plane.h / 2 - (py + from[1] - (fit.y0 + fit.y1) / 2) * scale];
  const fixed = ([px, py]) => at([px - from[0], py - from[1]]);
  if (wild(params)) polyline(c, [fixed([0, 0]), fixed([frame.expected[0] * frame.n, frame.expected[1] * frame.n])], theme.soft, 1.5, [5, 5]);
  else polyline(c, [fixed([0, 0]), fixed(frame.whole)], theme.soft, 1.5, [5, 5]);
  c.lineCap = "round";
  for (let i = 1; i < chain.length; i++) polyline(c, [at(chain[i - 1]), at(chain[i])], ink([chain[i][0] - chain[i - 1][0], chain[i][1] - chain[i - 1][1]], theme), small ? 2 : 2.5);
  c.lineCap = "butt";
  if (frame.n) pointer(c, at([0, 0]), at(frame.sum), theme.strong);
}
/** An arrow from one place to another. */
function pointer(c, [x0, y0], [x1, y1], style) {
  const length = Math.hypot(x1 - x0, y1 - y0);
  if (length < 2) return;
  const [ux, uy] = [(x1 - x0) / length, (y1 - y0) / length];
  const head = Math.min(13, 0.5 * length);
  polyline(c, [[x0, y0], [x1 - ux * head * 0.8, y1 - uy * head * 0.8]], style, 3);
  c.beginPath();
  c.moveTo(x1, y1);
  c.lineTo(x1 - ux * head - uy * head * 0.45, y1 - uy * head + ux * head * 0.45);
  c.lineTo(x1 - ux * head + uy * head * 0.45, y1 - uy * head - ux * head * 0.45);
  c.closePath();
  c.fillStyle = style;
  c.fill();
}

function chart(c, { frame, params, w, h, theme }) {
  const base = h - 2;
  polyline(c, [[0, base], [w, base]], theme.rule, 1);
  if (wild(params)) {
    if (!frame.trace.length) return;
    const decades = Math.max(2, Math.log10(Math.max(frame.n, 1)));
    const [x, y] = [(n) => (Math.log10(n) / decades) * w, (v) => base - Math.min(v, 1) * (h - 8)];
    polyline(c, Array.from({ length: 61 }, (_, i) => 10 ** ((i / 60) * decades)).map((n) => [x(n), y(1 / Math.sqrt(n))]), theme.bar, 1.5);
    polyline(c, [[0, y(frame.limit)], [w, y(frame.limit)]], theme.soft, 1.5, [5, 5]);
    polyline(c, [...frame.trace, [frame.n, frame.mean]].map(([n, v]) => [x(n), y(v)]), theme.strong, 2);
    return;
  }
  if (frame.pattern) {
    const top = Math.max(...frame.pattern.map((p) => p[1]), 1e-6) * 1.12;
    const [x, y] = [(b) => ((b + REACH) / (2 * REACH)) * w, (v) => base - Math.min(v / top, 1) * (h - 10)];
    polyline(c, frame.pattern.map(([b, v]) => [x(b), y(v)]), theme.strong, 2);
    disc(c, x(params.detector), y(frame.sum[0] ** 2 + frame.sum[1] ** 2), 5, theme.paper, theme.strong, 2);
    return;
  }
  const [x, y] = [(r) => (r / REACH) * w, (v) => base - (v / 1.45) * (h - 6)];
  polyline(c, [[0, y(1)], [w, y(1)]], theme.soft, 1.5, [5, 5]);
  polyline(c, frame.trace.map(([r, v]) => [x(r), y(v)]), theme.strong, 2);
}
