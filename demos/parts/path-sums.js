// Ways to add up the paths of a particle from a source at 0 to a detector, 2 units of time away, for demos/path-integral.js:
//
//   KinkSum       every path with one kink, taken in order from the straight one outwards, through open space or slits
//   RandomPaths   zigzags with any number of kinks drawn at random, as arrows, or as weights in imaginary time
//   Slices        every place of every kink, worked out as Gaussian integrals one slice of time after the other
//
// Mass 1. A wall, if there is one, is crossed at half time.

import { qm } from "../kit/qm.js";

export const REACH = 4; // kinks up to this far from the straight path, and half of the screen
export const HALF = 1; // time from the source to the wall, and from it to the detector
export const LINES = 90; // paths drawn as lines at most
export const CUT = 1023; // kinks at which a path of the infinite kind is cut off, to be drawn
const POINTS = 700; // places kept along the chain of arrows at most
const SCREEN = Array.from({ length: 161 }, (_, i) => -REACH + (i * REACH) / 80); // where the pattern is worked out
const FOLLOW = { every: 40, deepest: 40, lines: 14 }; // paths for each doubling of the magnifier, doublings before it starts over, paths drawn

export const slits = ({ wall, separation, width }) => {
  const at = { none: null, one: [0], two: [-separation / 2, separation / 2] }[wall];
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
/** What the slits let through against no wall at all: the amplitude at `b` as [re, im], and its brightness along the screen. */
function opened(k, openings, unit, force) {
  const at = (b) => {
    const z = openings.map(([y0, y1]) => k.opening(0, b - force * HALF ** 2, y0, y1));
    return [z.reduce((s, v) => s + v.re, 0) / unit, z.reduce((s, v) => s + v.im, 0) / unit];
  };
  return { at, pattern: () => SCREEN.map((b) => [b, at(b).reduce((s, v) => s + v * v, 0)]) };
}

/** Every path with one kink, or as many as the slits let through, added from the straight one outwards. */
export class KinkSum {
  t = 0;
  constructor({ wall, hbar, detector: aim, separation, width, lines = LINES, force = 0 }) {
    this.drawn = lines;
    Object.assign(this, { aim, force });
    // A steady force adds F·t·y to the action, and what does not depend on the kink y. That is a free particle with a detector F·t² further down,
    // and one more angle that all arrows share.
    const detector = aim - force * HALF ** 2;
    const common = ((aim ** 2 - detector ** 2) / (2 * HALF) + (force * HALF * aim) / 2 - (force ** 2 * HALF ** 3) / 12) / hbar;
    const turned = ([x, y]) => (force ? [x * Math.cos(common) - y * Math.sin(common), x * Math.sin(common) + y * Math.cos(common)] : [x, y]);
    this.k = qm.paths.kinked({ t1: HALF, t2: HALF, hbar });
    this.openings = slits({ wall, separation, width });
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
    const through = opened(this.k, ranges, unit, force);
    this.goal = turned(through.at(aim));
    this.whole = turned([whole.re / unit, whole.im / unit]);
    this.pattern = this.openings && through.pattern(); // by the closed form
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
      kind: "one", n, end: this.end, lines, chain, sum: this.sums[n], goal: this.goal, whole: this.whole, zone: this.k.zone, straight: legs(this.at, this.aim, this.force),
      edges: [1, -1].map((side) => legs(this.at + side * this.k.zone, this.aim, this.force)),
      openings: this.openings, pattern: this.pattern, brightness: this.goal[0] ** 2 + this.goal[1] ** 2,
      reached: n ? Math.abs(this.kinks[n - 1] - this.at) : 0,
      trace: this.openings ? null : this.sums.filter((_, i) => i % every === 0 && i <= n).map((s, i) => [Math.abs(this.kinks[Math.max(i * every - 1, 0)] - this.at), Math.hypot(...s)]),
    };
  }
}

/**
 * Zigzags with `kinks` free kinks, at random, their extra action spread over a few ħ. The clock counts paths.
 *
 * With a wall one of the kinks is on it. Its place is drawn evenly over the slits, and the others are zigzags from the source to there and from
 * there on. The extra action is then that of the path with this one kink, and that of the two zigzags. So the mean arrow is the mean over the
 * slits of the one-kink arrows, times (1 − is)^(−(K − 1)/2), which is known, and the same for every place on the screen.
 *
 * In imaginary time a path has the weight e^(−S/ħ) and no arrow. The zigzags are drawn as often as their weight says, and count 1 each. The place in
 * the slits is drawn evenly, and counts with the weight of its one kink.
 */
export class RandomPaths {
  constructor({ wall = "none", hbar, detector, separation, width, kinks, spread = 1, lines = LINES, force = 0, sum = "many", imaginary = "no" }, { random = Math.random } = {}) {
    const infinite = sum === "infinite";
    imaginary = imaginary === "yes";
    if (infinite) kinks = CUT;
    if (imaginary) [spread, force] = [1, 0];
    Object.assign(this, { hbar, detector, kinks, spread, force, imaginary, infinite, drawn: lines, random, due: 0, n: 0, sum: [0, 0], squares: 0, chain: [[0, 0]], group: 1, latest: [], trace: [], mark: 1 });
    this.openings = slits({ wall, separation, width });
    const mean = qm.paths.meanArrow({ kinks: this.openings ? kinks - 1 : kinks, spread });
    this.own = imaginary ? [1, 0] : [mean.re, mean.im]; // the mean arrow of the zigzags by themselves
    if (this.openings) this.#behind(wall);
    else {
      this.dt = (2 * HALF) / (kinks + 1);
      this.times = Array.from({ length: kinks + 2 }, (_, j) => j / (kinks + 1));
      this.straight = this.times.map((s) => detector * s);
      // Under a steady force the path of least action is a parabola, and the action of every other path exceeds it by as much as without one.
      this.bend = this.times.map(bow(force, 2 * HALF));
      this.least = qm.paths.action({ x: this.straight, dt: this.dt });
      this.expected = this.own;
      if (imaginary) this.#middle();
    }
    if (infinite) this.follow = { from: 0, path: null, window: null };
  }
  /** What there is to know beforehand about paths through slits. */
  #behind() {
    const { hbar, detector, force, kinks, openings, imaginary } = this;
    this.sides = [Math.floor(kinks / 2), kinks - 1 - Math.floor(kinks / 2)].map((free) => ({ free, dt: HALF / (free + 1) }));
    this.times = this.sides.flatMap(({ free }, i) => Array.from({ length: free + 1 }, (_, j) => (i + j / (free + 1)) / 2)).concat(1);
    this.bend = this.times.map((s) => bow(force, HALF)((2 * s) % 1));
    this.aim = detector - force * HALF ** 2; // as in KinkSum
    this.at = this.aim / 2;
    this.straight = this.times.map((s) => detector * s + bow(force, 2 * HALF)(s));
    this.wide = openings.reduce((s, [a, b]) => s + b - a, 0);
    const size = this.wide / Math.sqrt(Math.PI * hbar); // what a mean arrow of 1 comes to, against no wall
    this.gain = size / Math.hypot(...this.own);
    if (imaginary) {
      const over = (f) => openings.reduce((s, [a, b]) => s + Array.from({ length: 200 }, (_, i) => f(a + ((i + 0.5) * (b - a)) / 200)).reduce((p, v) => p + v, 0) * (b - a) / 200, 0) / this.wide;
      this.expected = [over((y) => Math.exp(-((y - this.at) ** 2) / hbar)), 0];
      this.pattern = SCREEN.map((b) => [b, size * over((y) => Math.exp(-(y * y + (b - y) ** 2) / (2 * hbar)))]);
      this.seen = Math.exp(-(detector ** 2) / (4 * hbar)); // the pattern goes by the sum straight ahead, and not by the one at the detector
    } else {
      const k = qm.paths.kinked({ t1: HALF, t2: HALF, hbar });
      const whole = k.whole.kernel(0, this.aim);
      const unit = Math.hypot(whole.re, whole.im);
      const through = opened(k, openings, unit, force);
      const [x, y] = through.at(detector);
      const middle = k.arrow(0, this.at, this.aim); // one arrow, of the straight path: the mean is told against its direction
      const long = Math.hypot(middle.re, middle.im);
      const mean = [(x * middle.re + y * middle.im) / long / size, (y * middle.re - x * middle.im) / long / size];
      this.expected = [mean[0] * this.own[0] - mean[1] * this.own[1], mean[0] * this.own[1] + mean[1] * this.own[0]];
      this.pattern = through.pattern();
    }
    this.brightness = (size * Math.hypot(...this.expected)) / Math.hypot(...this.own);
    if (!imaginary) this.brightness **= 2;
    if (imaginary || !this.infinite) this.screen = { re: new Float64Array(SCREEN.length), im: new Float64Array(SCREEN.length) };
  }
  /** Where the paths are at half time, counted, and as it should be: a bell curve. With an even number of kinks none is there, and one is drawn between the two in the middle. */
  #middle() {
    this.middle = { mean: this.detector / 2, sigma: Math.sqrt((this.hbar * HALF) / 2), first: 0, second: 0, bins: new Float64Array(64) };
  }
  get t() {
    return this.due;
  }
  advance(by) {
    this.due += by;
    while (this.n < Math.floor(this.due + 1e-6)) this.#one();
  }
  /** How far a zigzag of so many steps is from the straight line between its ends. */
  #walk(steps, dt) {
    const step = Math.sqrt(this.hbar * this.spread * dt);
    const walk = [0];
    for (let j = 0; j < steps; j++) walk.push(walk[j] + step * this.#normal());
    const last = walk[steps];
    return walk.map((w, j) => w - (last * j) / steps);
  }
  #normal() {
    return Math.sqrt(-2 * Math.log(1 - this.random())) * Math.cos(2 * Math.PI * this.random());
  }
  #one() {
    const { hbar, imaginary } = this;
    let points;
    let arrow = [1, 0];
    if (this.openings) {
      let y = this.random() * this.wide;
      const [from] = this.openings.find(([a, b], i) => y < b - a || i === this.openings.length - 1 || ((y -= b - a), false));
      y += from;
      const walks = this.sides.map(({ free, dt }) => this.#walk(free + 1, dt));
      points = [...walks[0].slice(0, -1).map((w, j) => w + (y * j) / (this.sides[0].free + 1)), ...walks[1].map((w, j) => y + w + ((this.detector - y) * j) / (this.sides[1].free + 1))];
      const zigzag = imaginary ? 0 : walks.reduce((s, x, i) => s + qm.paths.action({ x, dt: this.sides[i].dt }), 0) / hbar;
      const extra = (y - this.at) ** 2 / (HALF * hbar);
      arrow = imaginary ? [Math.exp(-extra), 0] : [Math.cos(extra + zigzag), Math.sin(extra + zigzag)];
      if (this.screen) this.#land(y, zigzag);
    } else {
      points = this.#walk(this.kinks + 1, this.dt).map((w, j) => this.straight[j] + w);
      if (!imaginary) {
        const turn = (qm.paths.action({ x: points, dt: this.dt }) - this.least) / hbar;
        arrow = [Math.cos(turn), Math.sin(turn)];
      } else {
        const { middle } = this;
        const j = (this.kinks + 1) / 2;
        const x = Number.isInteger(j) ? points[j] : (points[j - 0.5] + points[j + 0.5]) / 2 + Math.sqrt((hbar * this.dt) / 4) * this.#normal();
        middle.first += x;
        middle.second += (x - middle.mean) ** 2;
        const bin = Math.floor(((x + REACH) / (2 * REACH)) * middle.bins.length);
        if (bin >= 0 && bin < middle.bins.length) middle.bins[bin]++;
      }
    }
    this.sum = [this.sum[0] + arrow[0], this.sum[1] + arrow[1]];
    this.squares += arrow[0] ** 2 + arrow[1] ** 2;
    this.n++;
    const line = { points: points.map((x, j) => x + this.bend[j]), arrow };
    this.latest = [...this.latest.slice(1 - Math.min(this.drawn, this.infinite ? FOLLOW.lines : Infinity)), line];
    if (this.follow) this.#deeper(line.points);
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
  /** The same path with its second half turned to every other place on the screen: only the action of its one kink changes, by −y·b. */
  #land(y, zigzag) {
    const { re, im } = this.screen;
    const { hbar } = this;
    if (this.imaginary) {
      SCREEN.forEach((b, i) => (re[i] += Math.exp(-(y * y + (b - y) ** 2) / (2 * hbar))));
      return;
    }
    const first = (y * y - y * (SCREEN[0] - this.force * HALF ** 2)) / hbar + zigzag;
    const step = (-y * (SCREEN[1] - SCREEN[0])) / hbar;
    const [c, s] = [Math.cos(step), Math.sin(step)];
    let [u, v] = [Math.cos(first), Math.sin(first)];
    for (let i = 0; i < re.length; i++) {
      re[i] += u;
      im[i] += v;
      [u, v] = [u * c - v * s, u * s + v * c];
    }
  }
  /**
   * The magnifier over one of the infinite paths. Its window has 512 pieces of the path, and every so often it takes the middle half of them and
   * puts a new kink into each piece, where a random walk would have one. Heights are stretched by √2 each time that times are by 2, so it is never smooth.
   */
  #deeper(points) {
    const { follow, n } = this;
    const deep = Math.floor(n / FOLLOW.every) % FOLLOW.deepest;
    if (n > 1 && n % FOLLOW.every) return;
    if (n === 1 || !deep) {
      const [i, w] = [(CUT + 1) / 4, (CUT + 1) / 4];
      Object.assign(follow, { path: points, from: this.times[i], window: points.slice(i - w, i + w + 1).map((x) => x - points[i]) });
      return;
    }
    const kept = follow.window.slice(128, 385);
    const [size, off] = [Math.SQRT2, Math.sqrt((this.hbar * this.spread * 2 * HALF) / (CUT + 1) / 2)];
    follow.window = kept.flatMap((x, i) => (i ? [((kept[i - 1] + x) / 2) * size + off * this.#normal(), x * size] : [x * size]));
  }
  #lens() {
    const { follow } = this;
    if (!follow?.window) return null;
    const turns = (this.due / FOLLOW.every) % FOLLOW.deepest;
    const part = this.due < this.n ? 0 : turns % 1;
    const half = 256 * 2 ** -part;
    const [a, b] = [Math.floor(256 - half), Math.ceil(256 + half)];
    const tall = 2.4 * Math.sqrt(this.hbar * this.spread * 2 * HALF * (256 / (CUT + 1))) * 2 ** (-part / 2);
    return {
      points: follow.window.slice(a, b + 1).map((x, i) => [(a + i - 256) / half, x / tall]), closer: 2 ** turns, path: follow.path, at: [follow.from, follow.path[(CUT + 1) / 4]],
      size: [0.25 * 2 ** -turns, 2.4 * Math.sqrt(this.hbar * this.spread * 2 * HALF * (256 / (CUT + 1))) * 2 ** (-turns / 2)],
    };
  }
  frame() {
    const { n, sum, expected, latest, trace, imaginary, infinite, kinks, openings, middle, screen, spread } = this;
    const mean = Math.hypot(...sum) / Math.max(n, 1);
    const limit = Math.hypot(...expected);
    // How far off chance alone puts the mean: 1/√n for arrows of length 1 that point anywhere.
    const chance = Math.sqrt(Math.max(imaginary ? this.squares / Math.max(n, 1) - mean ** 2 : 1, 0) / Math.max(n, 1));
    const open = openings && {
      openings, pattern: this.pattern, brightness: this.brightness,
      // From the paths so far, by the factor that is known: the share of the brightness, or in imaginary time of the sum, and how far chance puts it off.
      came: !screen ? null : imaginary ? this.gain * mean : (this.gain * mean) ** 2,
      give: !screen ? null : imaginary ? this.gain * chance : Math.SQRT2 * this.gain * mean * this.gain * chance + (this.gain * chance) ** 2,
      seen: this.seen ?? 1,
      guess: screen && n ? SCREEN.map((b, i) => [b, imaginary ? (this.gain * screen.re[i]) / n : (this.gain / n) ** 2 * (screen.re[i] ** 2 + screen.im[i] ** 2)]) : null,
    };
    return {
      kind: "random", n, imaginary, infinite, kinks, lines: latest, times: this.times, chain: [...this.chain, sum], sum, expected, trace, straight: this.straight.map((x, j) => (openings ? x : x + this.bend[j])), mean, limit, chance,
      off: Math.hypot(sum[0] / Math.max(n, 1) - expected[0], sum[1] / Math.max(n, 1) - expected[1]),
      // The logarithm of the paths needed for a mean arrow three times as long as the scatter.
      need: Math.log10(9) + ((openings ? kinks - 1 : kinks) / 2) * Math.log10(1 + spread ** 2) - (openings ? 2 * Math.log10(Math.max(limit / Math.hypot(...this.own), 1e-12)) : 0),
      ...open,
      middle: middle && { ...middle, width: n > 1 ? Math.sqrt(middle.second / n) : 0, bins: [...middle.bins] },
      lens: this.#lens(),
    };
  }
}

/**
 * The sum over every place of every kink, for a particle in a trap ½ω²x² whose time is cut into slices. In each slice the potential is taken half at its
 * start and half at its end, and the integrals over the kinks are Gaussian, so there is one number for all N − 1 of them: the kernel over n slices is
 * √(1/2πiħB)·e^{i(A(x² + y²)/2 − xy)/ħB} with A = Tₙ(c) and B = εUₙ₋₁(c), where c = 1 − ε²ω²/2. With more slices A and B tend to cos ωt and sin(ωt)/ω.
 */
export function kernels(slices, dt, trap) {
  const c = 1 - (dt * trap) ** 2 / 2;
  const [A, B] = [[1, c], [0, dt]];
  for (let j = 2; j <= slices; j++) {
    A.push(2 * c * A[j - 1] - A[j - 2]);
    B.push(2 * c * B[j - 1] - B[j - 2]);
  }
  return Array.from({ length: slices + 1 }, (_, j) => ({ A: A[j], B: B[j] }));
}
/** The exact kernel over a time. */
const swing = (t, trap) => ({ A: Math.cos(trap * t), B: trap ? Math.sin(trap * t) / trap : t });
export const MAP = { rows: 128 };
const BLUR = 0.12; // over how wide a stretch of places the map shows what is left

/** The clock counts slices. With a wall there are as many before it as after it. */
export class Slices {
  t = 0;
  constructor({ wall, hbar, detector, separation, width, trap, slices: most }) {
    Object.assign(this, { hbar, detector, trap, openings: slits({ wall, separation, width }), done: new Map() });
    this.most(most);
    this.unit = Math.sqrt(1 / (4 * Math.PI * hbar * HALF)); // the free propagator's length
    if (this.openings) {
      const each = Math.max(32, Math.ceil((20 * (this.openings[0][1] - this.openings[0][0])) / hbar));
      this.places = this.openings.map(([a, b]) => Array.from({ length: each }, (_, i) => a + ((i + 0.5) * (b - a)) / each));
      this.step = (this.openings[0][1] - this.openings[0][0]) / each;
      const half = swing(HALF, trap);
      this.exact = this.#through(half, detector);
      this.pattern = this.#pattern(half);
    } else this.exact = this.#arrow(swing(2 * HALF, trap));
  }
  most(slices) {
    this.end = this.openings ? Math.max(2, 2 * Math.floor(slices / 2)) : slices;
    this.t = Math.min(this.t, this.end);
  }
  /** From the source to the detector with nothing in the way, against the length of the free propagator. The turn by 45° that all have in common is left out. */
  #arrow({ A, B }) {
    const [size, turn] = [Math.sqrt((2 * HALF) / B), (A * this.detector ** 2) / (2 * B * this.hbar)];
    return [size * Math.cos(turn), size * Math.sin(turn)];
  }
  /** Through the slits to b. Here the turn left out is one by 90°. */
  #through({ A, B }, b) {
    const [size, k] = [this.step / (2 * Math.PI * this.hbar * B) / this.unit, 1 / (this.hbar * B)];
    let [re, im] = [0, 0];
    for (const places of this.places) {
      for (const y of places) {
        const turn = k * (A * (y * y + (b * b) / 2) - y * b);
        re += size * Math.cos(turn);
        im += size * Math.sin(turn);
      }
    }
    return [re, im];
  }
  #pattern(half) {
    return SCREEN.map((b) => [b, this.#through(half, b).reduce((s, v) => s + v * v, 0)]);
  }
  advance(by) {
    this.t = Math.min(this.t + by, this.end);
  }
  seek(t) {
    this.t = Math.min(Math.max(t, 0), this.end);
  }
  /** All there is to know with so many slices. */
  #at(n) {
    if (!this.done.has(n)) {
      const half = this.openings ? n / 2 : n;
      const all = kernels(half, (2 * HALF) / n, this.trap);
      const arrow = this.openings ? this.#through(all[half], this.detector) : this.#arrow(all[n]);
      this.done.set(n, { arrow, all, off: Math.hypot(arrow[0] - this.exact[0], arrow[1] - this.exact[1]), pattern: this.openings && this.#pattern(all[half]), map: null });
    }
    return this.done.get(n);
  }
  /** What goes through each place at each kink on its way to the detector, all other kinks added up: re and im, column by column from the top. */
  #map(n) {
    const it = this.#at(n);
    if (it.map) return it.map;
    const { rows } = MAP;
    const [re, im] = [new Float32Array((n - 1) * rows), new Float32Array((n - 1) * rows)];
    const { hbar, detector: b } = this;
    const high = (2 * (REACH + 0.6)) / rows;
    const fine = 4;
    // Neighbours that point different ways cancel, by the same rule as everywhere: this is the mean over a small bell curve in which the angle runs at `rate`.
    const faded = (rate) => Math.exp(-((rate * BLUR) ** 2) / 2);
    const half = this.openings ? n / 2 : n;
    for (let j = 1; j < n; j++) {
      const column = (j - 1) * rows;
      const [before, after] = this.openings ? (j < half ? [it.all[j], it.all[half - j]] : [it.all[n - j], it.all[j - half]]) : [it.all[j], it.all[n - j]];
      for (let r = 0; r < rows; r++) {
        for (let q = 0; q < fine; q++) {
          const y = REACH + 0.6 - (r + (q + 0.5) / fine) * high;
          if (!this.openings) {
            const turn = ((before.A * y * y) / before.B / 2 + (after.A * (y * y + b * b)) / after.B / 2 - (y * b) / after.B) / hbar;
            const a = faded(((before.A / before.B + after.A / after.B) * y - b / after.B) / hbar) / fine;
            re[column + r] += a * Math.cos(turn);
            im[column + r] += a * Math.sin(turn);
          } else if (j === half) {
            if (!this.openings.some(([p, s]) => y > p && y < s)) continue;
            const turn = ((it.all[half].A * (y * y + (b * b) / 2)) / it.all[half].B - (y * b) / it.all[half].B) / hbar;
            const a = faded(((2 * it.all[half].A * y - b) / it.all[half].B) / hbar) / fine;
            re[column + r] += a * Math.cos(turn);
            im[column + r] += a * Math.sin(turn);
          }
        }
      }
      if (this.openings && j !== half) this.#fan({ re, im, column, high, fine, near: before, far: after, whole: it.all[half], first: j < half, faded });
    }
    return (it.map = { re, im });
  }
  /**
   * A column before or after the wall. `near` leads from the end on this side, the source or the detector, to the column, `far` from the column to the
   * wall, and `whole` from the wall to the other end. The sum over the slits goes place by place, and its angle is linear in y, so each place needs four sines only.
   */
  #fan({ re, im, column, high, fine, near, far, whole, first, faded }) {
    const { hbar } = this;
    const { rows } = MAP;
    const [end, other] = first ? [0, this.detector] : [this.detector, 0];
    const top = REACH + 0.6 - high / (2 * fine);
    const count = rows * fine;
    const [u, v] = [new Float64Array(count), new Float64Array(count)];
    for (const places of this.places) {
      const [p, q] = [new Float64Array(count), new Float64Array(count)];
      for (const w of places) {
        const start = ((far.A * w * w) / far.B / 2 + (whole.A * (w * w + other * other)) / whole.B / 2 - (w * other) / whole.B - (top * w) / far.B) / hbar;
        const step = ((high / fine) * w) / far.B / hbar;
        const [c, s] = [Math.cos(step), Math.sin(step)];
        let [x, y] = [Math.cos(start), Math.sin(start)];
        for (let i = 0; i < count; i++) {
          p[i] += x;
          q[i] += y;
          [x, y] = [x * c - y * s, x * s + y * c];
        }
      }
      const middle = (places[0] + places.at(-1)) / 2;
      for (let i = 0; i < count; i++) {
        const y = top - (i * high) / fine;
        const turn = ((near.A * (y * y + end * end)) / near.B / 2 - (y * end) / near.B + (far.A * y * y) / far.B / 2) / hbar;
        const a = faded(((near.A / near.B + far.A / far.B) * y - end / near.B - middle / far.B) / hbar);
        const [c, s] = [a * Math.cos(turn), a * Math.sin(turn)];
        u[i] += p[i] * c - q[i] * s;
        v[i] += p[i] * s + q[i] * c;
      }
    }
    let most = 1e-9;
    for (let r = 0; r < rows; r++) {
      let [x, y] = [0, 0];
      for (let i = r * fine; i < (r + 1) * fine; i++) {
        x += u[i];
        y += v[i];
      }
      re[column + r] = x;
      im[column + r] = y;
      most = Math.max(most, Math.hypot(x, y));
    }
    for (let r = 0; r < rows; r++) {
      re[column + r] /= most;
      im[column + r] /= most;
    }
  }
  frame() {
    const n = this.openings ? Math.max(2, 2 * Math.floor(this.t / 2 + 1e-6)) : Math.max(1, Math.floor(this.t + 1e-6));
    const it = this.#at(n);
    const [step, first] = this.openings ? [2, 2] : [1, 1];
    const past = [];
    for (let j = first; j <= n; j += step) past.push([j, ...this.#at(j).arrow, this.#at(j).off]);
    const { detector, trap, exact } = this;
    // The path of least action, cut into slices and as it is.
    const smooth = Array.from({ length: 41 }, (_, i) => (detector * swing((i / 40) * 2 * HALF, trap).B) / swing(2 * HALF, trap).B);
    const cut = this.openings ? null : it.all.map(({ B }) => (detector * B) / it.all[n].B);
    return {
      kind: "slices", n, end: this.end, trap, openings: this.openings, sum: it.arrow, goal: exact, past, off: it.off, share: it.off / Math.max(Math.hypot(...exact), 1e-9),
      brightness: Math.hypot(...exact) ** 2, guess: it.pattern, pattern: this.pattern ?? null, straight: this.openings ? null : smooth, cut, map: n > 1 ? this.#map(n) : null,
    };
  }
}
