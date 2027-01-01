// Bowling with a wave: it rolls down the lane at ten pins, goes round and between them all at once, and then one of them is asked
// whether it was hit. The simulation first, then the picture.

import { COLOUR } from "./kit/colour.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { percent, polyline } from "./kit/draw.js";
import { inTurn } from "./kit/effects.js";
import { gentle } from "./kit/gentle.js";
import { canvas, surface } from "./kit/pictures.js";
import { BODIES, PINS, freshRack, marks, score, topple } from "./parts/pins.js";
import { count, soft } from "./parts/table.js";
import { slab } from "./tunnelling.js";
import { qm } from "./kit/qm.js";

export const LANE = {
  n: [256, 128], length: [40, 16], center: [-3, 0], half: 5.25, start: -15, long: 1.4, dt: 0.01, chunk: 4,
  front: 2.5, pit: 10, soak: 14, push: 0.7, turns: 48, trip: 42,
};
const RADIUS = BODIES.ball + BODIES.pin; // from the ball's centre to the pin's when they touch
const ALL = PINS.map((_, i) => i);
const SPLIT = [6, 9]; // the back corners, as places in PINS
const { cos, sin, tan, atan2, hypot, abs, PI } = Math;

/** The packet's middle, `ahead` down the lane from where it starts. `side` is the way it is pushed: 1, 0 or −1. */
export const path = ({ stand, aim, speed }, side, ahead) => {
  const a = (aim * PI) / 180;
  const time = ahead / (speed * cos(a));
  return stand + ahead * tan(a) + (side * LANE.push * time * time) / 2;
};
const sides = { none: [0], left: [1], right: [-1], both: [1, -1] };

/** One ball on its way: a wave for each way its spin can point, and pins that soak up what reaches them. */
export class Throw {
  constructor({ stand, aim, waist, speed, spin }, standing) {
    const { n, length, center, start, long, dt, front, pit, soak, push, half, trip } = LANE;
    const grid = qm.Grid2D.periodic({ n, length, center });
    const a = (aim * PI) / 180;
    const [vx, vy] = [speed * cos(a), speed * sin(a)];
    const flight = -start / vx; // until the packet's middle is level with the head pin
    const along = qm.packets.freeGaussian({ sigma0: long, x0: start, k0: vx }).psi(grid.x);
    // Across the lane it is thrown so as to be narrowest at the head pin, which makes it wide here.
    const across = qm.packets.freeGaussian({ sigma0: waist, x0: stand + vy * flight, k0: vy });
    this.width = across.sigma(-flight);
    const wave = grid.normalize(grid.product(along, across.psi(grid.y, -flight)));
    const thin = qm.evolve1d.absorbingMask({ grid: grid.gx, width: front });
    const deep = qm.evolve1d.absorbingMask({ grid: grid.gx, width: center[0] + length[0] / 2 - pit });
    const gutters = qm.evolve1d.absorbingMask({ grid: grid.gy, width: length[1] / 2 - half });
    const mask = grid.product(grid.x.map((x, i) => (x < center[0] ? thin[i] : deep[i])), gutters);
    this.cells = []; // of each standing pin: [pin, cell]
    for (const pin of standing) {
      const [px, py] = PINS[pin];
      for (let i = 0; i < grid.nx; i++) {
        if (abs(grid.x[i] - px) > RADIUS + 1) continue;
        for (let j = 0; j < grid.ny; j++) {
          const s = soft(hypot(grid.x[i] - px, grid.y[j] - py) - RADIUS, 0.3 * grid.dy);
          if (s < 1e-3) continue;
          const q = i * grid.ny + j;
          mask[q] *= Math.exp(-soak * dt * s);
          this.cells.push([pin, q]);
        }
      }
    }
    Object.assign(this, { grid, standing, speed, start, done: 0, steps: Math.ceil(trip / vx / dt / LANE.chunk) });
    this.taken = new Float64Array(grid.size); // the chance soaked up in each cell so far
    this.flow = [new Float64Array(grid.size), new Float64Array(grid.size)]; // and the momentum it came with, times that chance
    this.parts = sides[spin].map((side) => {
      const V = new Float64Array(grid.size);
      if (side) for (let i = 0, q = 0; i < grid.nx; i++) for (let j = 0; j < grid.ny; j++, q++) V[q] = -side * push * grid.y[j];
      return {
        side, weight: 1 / sides[spin].length, absorbed: new Float64Array(grid.size),
        psi: { re: wave.re.slice(), im: wave.im.slice() }, stepper: qm.evolve2d.splitStep({ grid, V, dt, mask }),
      };
    });
    this.unit = Math.sqrt(wave.re.reduce((m, v, q) => Math.max(m, v * v + wave.im[q] ** 2), 0));
  }
  /** Goes on to a share of the trip, from 0 to 1. */
  to(share) {
    const { grid: { ny, dx, dy, dA }, cells, taken, flow } = this;
    const goal = Math.min(count(share, 1 / this.steps), this.steps);
    for (; this.done < goal; this.done++) {
      for (const part of this.parts) {
        const { absorbed, weight } = part;
        const { re, im } = (part.psi = part.stepper.step(part.psi, LANE.chunk, absorbed));
        for (const [, q] of cells) {
          // What this cell took since last time, and Im(ψ*∇ψ)/|ψ|², the local momentum of what is there.
          const p = re[q] * re[q] + im[q] * im[q];
          const more = absorbed[q] - (part.before?.[q] ?? 0);
          if (p < 1e-14 || more <= 0) continue;
          const slope = (d) => (re[q] * (im[q + d] - im[q - d]) - im[q] * (re[q + d] - re[q - d])) / p;
          flow[0][q] += weight * more * dA * (slope(ny) / (2 * dx));
          flow[1][q] += weight * more * dA * (slope(1) / (2 * dy));
        }
        part.before ??= new Float64Array(absorbed.length);
        for (const [, q] of cells) part.before[q] = absorbed[q];
      }
    }
    taken.fill(0);
    for (const { absorbed, weight } of this.parts) for (let q = 0; q < taken.length; q++) taken[q] += weight * absorbed[q] * dA;
  }
  /** The chance that each pin was touched first, by place in PINS. */
  touched() {
    const out = new Array(10).fill(0);
    for (const [pin, q] of this.cells) out[pin] += this.taken[q];
    return out;
  }
  /** The chance that is still on its way. */
  left() {
    return this.parts.reduce((s, { psi, weight }) => s + weight * this.grid.norm(psi) ** 2, 0);
  }
  /**
   * Every way it can turn out, with its chance: a touch of a pin at one of `turns` places round it, or a miss. The place and the
   * direction of a touch are those of the flow that the pin soaked up, traced back to its rim.
   */
  outcomes() {
    const { grid, taken, flow, parts } = this;
    const { half, pit, turns, front } = LANE;
    const at = (q) => [grid.x[Math.floor(q / grid.ny)], grid.y[q % grid.ny]];
    const touches = new Map();
    const pinned = new Uint8Array(grid.size);
    for (const [pin, q] of this.cells) {
      pinned[q] = 1;
      const p = taken[q];
      if (p < 1e-12) continue;
      const long = hypot(flow[0][q], flow[1][q]) || 1;
      const [u, v] = [flow[0][q] / long, flow[1][q] / long];
      const [x, y] = at(q);
      const [dx, dy] = [x - PINS[pin][0], y - PINS[pin][1]];
      const b = dx * u + dy * v;
      const back = b + Math.sqrt(Math.max(b * b - dx * dx - dy * dy + RADIUS * RADIUS, 0));
      const turn = (atan2(dy - back * v, dx - back * u) / (2 * PI) + 1) % 1;
      const key = pin * turns + (Math.floor(turn * turns) % turns);
      const it = touches.get(key) ?? { kind: "pin", pin, at: ((key % turns) + 0.5) * ((2 * PI) / turns), p: 0, u: 0, v: 0 };
      it.p += p;
      it.u += p * u;
      it.v += p * v;
      touches.set(key, it);
    }
    const miss = Object.fromEntries(["left", "right", "through", "back"].map((kind) => [kind, { kind, p: 0, y: 0 }]));
    const tally = (q, p) => {
      if (pinned[q] || !p) return;
      const [x, y] = at(q);
      const it = miss[y > half && x < pit ? "left" : y < -half && x < pit ? "right" : x < grid.x[0] + front + 6 ? "back" : "through"];
      it.p += p;
      it.y += p * y;
    };
    for (let q = 0; q < taken.length; q++) tally(q, taken[q]);
    // The little that is still between the pins when the clock runs out counts by where it is.
    for (const { psi: { re, im }, weight } of parts) for (let q = 0; q < re.length; q++) tally(q, weight * (re[q] ** 2 + im[q] ** 2) * grid.dA);
    return [
      ...[...touches.entries()].sort(([a], [b]) => a - b).map(([, { u, v, ...it }]) => ({ ...it, heading: atan2(v, u) })),
      ...Object.values(miss).map(({ y, ...it }) => ({ ...it, y: it.p ? y / it.p : 0 })),
    ];
  }
  /** The wave in units of its peak at the start. With two ways of the spin: the size of both, in the colour of the larger. */
  texture(fade = 1) {
    const { parts, unit, grid } = this;
    const out = new Float32Array(2 * grid.size);
    const k = fade / unit;
    if (parts.length === 1) {
      const { re, im } = parts[0].psi;
      for (let q = 0; q < re.length; q++) {
        out[2 * q] = k * re[q];
        out[2 * q + 1] = k * im[q];
      }
      return out;
    }
    const [a, b] = parts.map((p) => p.psi);
    for (let q = 0; q < a.re.length; q++) {
      const [p, r] = [a.re[q] ** 2 + a.im[q] ** 2, b.re[q] ** 2 + b.im[q] ** 2];
      const by = p >= r ? a : b;
      const more = k * Math.sqrt((p + r) / 2 / (Math.max(p, r) || 1));
      out[2 * q] = more * by.re[q];
      out[2 * q + 1] = more * by.im[q];
    }
    return out;
  }
}

/** Picks one of several things that have a chance `p` each. */
export function draw(list, random) {
  let u = random() * list.reduce((s, it) => s + it.p, 0);
  return list.find((it) => (u -= it.p) < 0) ?? list.at(-1);
}

// --- the game -------------------------------------------------------------------------------------------------------------------------
/** Seconds: a ball rolls, its pins fall, the result stands. `quick` is how much of the pins' own time goes by in one of them. */
export const TIMES = { roll: 5, fall: 2.6, rest: 1.6, quick: 1.9 };

/**
 * The lane with its clock, in seconds. Until somebody bowls it throws warm-up balls by itself, which do not count. Then it is a game
 * and waits for each ball.
 */
export class Game {
  t = 0;
  constructor(params, { random }) {
    Object.assign(this, { random, params, warm: true, balls: [], tries: 0, made: 0, result: null });
    this.#rack();
    this.#roll();
  }
  get split() {
    return this.params.play === "split";
  }
  #rack() {
    this.standing = this.split ? [...SPLIT] : [...ALL];
  }
  #enter(phase) {
    this.phase = phase;
    this.since = 0;
  }
  #ready() {
    this.ball = new Throw(this.params, this.standing);
    this.result = null;
  }
  #roll() {
    this.#ready();
    this.#enter("roll");
  }
  /** Asks the pins. */
  #measure() {
    const { ball, standing } = this;
    const ways = ball.outcomes();
    const speed = ball.speed;
    const { bounce } = this.params;
    const fell = new Map(ways.map((w) => [w, w.kind === "pin" ? topple({ standing, first: w.pin, at: w.at, heading: w.heading, speed, bounce }).down.length : 0]));
    const hit = draw(ways, this.random);
    const odds = new Array(standing.length + 1).fill(0);
    for (const [w, n] of fell) odds[n] += w.p;
    const whole = odds.reduce((s, v) => s + v, 0);
    const play = hit.kind === "pin" ? topple({ standing, first: hit.pin, at: hit.at, heading: hit.heading, speed, bounce }, { trace: true }) : null;
    this.result = { hit, n: fell.get(hit), odds: odds.map((v) => v / whole), touched: ball.touched(), play };
    if (!this.warm) {
      if (this.split) {
        this.tries++;
        if (this.result.n === 2) this.made++;
      } else this.balls = [...this.balls, this.result.n];
    }
    this.#enter("fall");
  }
  /** Clears the lane for the next ball. */
  #next() {
    if (this.warm || this.split) this.#rack();
    else if (freshRack(this.balls)) this.#rack();
    else {
      const down = this.result?.play?.down.map((d) => d.pin) ?? [];
      this.standing = this.standing.filter((pin) => !down.includes(pin));
    }
    if (this.warm) return this.#roll();
    this.#ready();
    this.#enter("aim");
  }
  get over() {
    return !this.split && score(this.balls).over;
  }
  advance(by) {
    this.t += by;
    for (let left = by; left > 1e-9;) {
      if (this.phase === "aim") return;
      const go = Math.min(left, TIMES[this.phase] - this.since);
      this.since += go;
      left -= go;
      const full = this.since >= TIMES[this.phase] - 1e-9;
      if (this.phase === "roll") {
        this.ball.to(full ? 1 : this.since / TIMES.roll);
        if (full) this.#measure();
      } else if (full && this.phase === "fall") this.#enter("rest");
      else if (full) this.#next();
    }
  }
  /** A new ball, thrown as the settings are. The first one starts the game. */
  bowl() {
    if (this.warm || this.over) this.newGame();
    else if (this.phase === "roll") return;
    else if (this.phase !== "aim") this.#next();
    this.#roll();
  }
  newGame() {
    Object.assign(this, { warm: false, balls: [], tries: 0, made: 0 });
    this.#rack();
    this.#ready();
    this.#enter("aim");
  }
  set(params, changed) {
    this.params = params;
    if (changed.includes("play")) return false;
    if (this.phase === "aim") this.#ready();
    else if (this.warm && this.phase === "roll") this.#roll();
    return true;
  }
  frame() {
    const { ball, phase, since, result, standing, warm, balls, tries, made } = this;
    const { x, y, nx, ny, dx, dy } = ball.grid;
    // Once somebody has looked, the wave is gone.
    const fade = phase === "roll" || phase === "aim" ? 1 : phase === "fall" ? Math.max(1 - since / 0.25, 0) : 0;
    const data = ball.texture(fade);
    const now = phase === "fall" ? since * TIMES.quick : phase === "rest" ? TIMES.fall * TIMES.quick : 0;
    const play = result?.play;
    const spot = (i) => play.path[Math.min(Math.round(now / play.step), play.path.length - 1)][i];
    const pins = standing.map((pin, i) => {
      const fallen = play?.down.find((d) => d.pin === pin && d.time <= now);
      if (!fallen) return { pin, at: PINS[pin], lean: 0, toward: 0 };
      const s = Math.min((now - fallen.time) / 0.75, 1);
      return { pin, at: spot(i + 1), lean: (PI / 2) * s * s, toward: fallen.heading };
    });
    const miss = result && !play ? { left: [2, 6.6], right: [2, -6.6], through: [11, result.hit.y], back: [-19, 0] }[result.hit.kind] : null;
    return {
      grid: { x, y, nx, ny, dx, dy }, data, phase, warm, pins, standing,
      touched: result?.touched ?? ball.touched(),
      marble: result ? (play ? spot(0) : miss) : null,
      result: result && { kind: result.hit.kind, pin: result.hit.pin ?? null, n: result.n, odds: result.odds, before: standing.length },
      balls, tries, made, width: ball.width, spare: [data],
    };
  }
}

// --- the picture ------------------------------------------------------------------------------------------------------------------------
const PIN = [[0.3, 0], [0.5, 0.45], [0.58, 1.0], [0.5, 1.6], [0.27, 2.25], [0.25, 2.5], [0.34, 2.9], [0.27, 3.25], [0.05, 3.4]];
const MARBLE = Array.from({ length: 9 }, (_, i) => [0.55 * sin((PI * i) / 8) + 0.001, 0.55 - 0.55 * cos((PI * i) / 8)]);
/** The name a bowler gives the pins: 1 is the head pin, and they count from left to right. */
const called = (pin) => String(pin + 1);

const limits = (name, v) => {
  const { min, max } = bowling.params[name];
  return Math.min(Math.max(v, min), max);
};
/** The angle that brings the ball from where it stands to a place on the lane, spin and all. */
function aimAt({ stand, speed, spin }, [x, y]) {
  const ahead = Math.max(x - LANE.start, 2);
  const [side] = spin === "both" ? [0] : sides[spin];
  const drift = path({ stand: 0, aim: 0, speed }, side, ahead);
  return Math.round(((atan2(y - drift - stand, ahead) * 180) / PI) * 4) / 4;
}
const onLane = (at) => Boolean(at) && abs(at[1]) <= LANE.half + 0.8 && at[0] >= LANE.start - 6 && at[0] <= LANE.pit;
const hand = gentle({
  cursor: "pointer",
  down(p, state, view) {
    const at = state.floor(p.x, p.y);
    if (!onLane(at)) return false;
    state.keep.moves = abs(at[0] - LANE.start) < 4 ? "stand" : "aim";
    return this.move(p, state, view);
  },
  move(p, { floor, params, keep }, view) {
    const at = floor(p.x, p.y);
    if (!at) return true;
    if (keep.moves === "stand") view.set({ stand: limits("stand", Math.round(10 * at[1]) / 10) });
    else view.set({ aim: limits("aim", aimAt(params, at)) });
    return true;
  },
  up: () => true,
  cancel: () => true,
  key(key, { params }, view) {
    if (key === "ArrowLeft" || key === "ArrowRight") view.set({ aim: limits("aim", params.aim + (key === "ArrowLeft" ? 0.5 : -0.5)) });
    else if (key === " " || key === "Enter") {
      view.act("bowl");
      view.play();
    } else return false;
    return true;
  },
}, { takes: (p, state) => onLane(state.floor(p.x, p.y)) });

/** Marks on the lane along the way the middle of the packet will go. */
function trail(params) {
  const out = [];
  for (const side of sides[params.spin]) {
    for (let ahead = 3; ahead < 14.5; ahead += 1.6) {
      const [y, on] = [path(params, side, ahead), path(params, side, ahead + 0.1)];
      if (abs(y) > LANE.half) break;
      const [x, a] = [LANE.start + ahead, atan2(on - y, 0.1)];
      const point = (u, v) => [x + u * cos(a) - v * sin(a), y + u * sin(a) + v * cos(a)];
      out.push({ outline: [point(0.5, 0), point(-0.35, 0.3), point(-0.35, -0.3)], height: 0.03, light: 0.45 });
    }
  }
  return out;
}

function scene({ frame, params }) {
  const { pins, touched, marble, phase, warm } = frame;
  const { half, pit } = LANE;
  const [x0, x1] = [-21.5, pit + 1];
  const shows = phase === "roll" || phase === "fall";
  return {
    field: { grid: frame.grid, data: frame.data },
    relief: 2.8,
    gain: 3,
    corners: (up) => [[-17.5, -4.5, 0], [-17.5, 4.5, 0], [pit, -6, 0], [pit, 6, 0], [8, -5, 5 * up], [8, 5, 5 * up]],
    solids: [
      slab(x0, x1, half, half + 0.18, 0.12), slab(x0, x1, -half - 0.18, -half, 0.12),
      ...(phase === "aim" || (warm && phase === "roll") ? trail(params) : []),
      ...pins.map(({ pin, at, lean, toward }) => ({
        lathe: PIN, rings: [0, 2, 4, 5, 7], at, lean, toward, light: 0.12 + 0.35 * Math.sqrt(shows ? touched[pin] : 0),
      })),
      ...(marble ? [{ lathe: MARBLE, rings: [2, 4, 6], at: marble, light: 0.4 }] : []),
    ],
    pins: phase === "roll" ? pins.filter(({ pin }) => touched[pin] >= 0.03).map(({ pin, at }) => ({ text: `${Math.round(100 * touched[pin])}%`, at: [...at, 4.1], rank: touched[pin] })) : [],
  };
}

/** The score sheet, and under it the chance of each number of pins. */
function sheet(c, { frame, params, theme, w, h }) {
  const { balls, warm, result, tries, made } = frame;
  const top = 44;
  c.textAlign = "center";
  if (params.play === "split") {
    c.font = c.font.replace("13px", "14px");
    c.fillStyle = theme.ink;
    c.fillText(tries ? `${made} of ${tries} splits picked up` : "Both corner pins, one ball", w / 2, 25);
  } else {
    const { frames } = score(balls);
    const wide = (w - 1) / 10.6;
    for (let f = 0; f < 10; f++) {
      const x = 0.5 + f * wide;
      const own = f === 9 ? 1.6 * wide : wide;
      c.strokeStyle = theme.rule;
      c.lineWidth = 1;
      c.strokeRect(x, 0.5, own, top - 4);
      const it = frames[f];
      if (!it) continue;
      c.fillStyle = theme.ink;
      marks(it.balls).forEach((m, i) => c.fillText(m, x + (own * (i + 0.5)) / (f === 9 ? 3 : 2) + (m === "X" && f < 9 ? own / 2 : 0), 16));
      c.fillStyle = theme.soft;
      if (it.total !== null) c.fillText(String(it.total), x + own / 2, 34);
    }
  }
  const odds = result?.odds;
  const n = (odds?.length ?? (params.play === "split" ? 3 : 11));
  const wide = w / n;
  const [y0, y1] = [top + 14, h - 16];
  polyline(c, [[0, y1], [w, y1]], theme.rule, 1);
  const most = Math.max(...(odds ?? [1]), 0.05);
  for (let i = 0; i < n; i++) {
    const tall = odds ? ((y1 - y0) * odds[i]) / most : 0;
    const it = result && result.n === i;
    c.fillStyle = it ? theme.strong : theme.bar;
    c.fillRect(i * wide + 2, y1 - tall, wide - 4, tall);
    c.fillStyle = it ? theme.ink : theme.soft;
    c.fillText(String(i), (i + 0.5) * wide, h - 3);
    if (it) c.fillText(`${Math.round(100 * odds[i])}%`, (i + 0.5) * wide, y1 - tall - 4);
  }
  if (!odds) {
    c.fillStyle = theme.soft;
    c.fillText(warm ? "The odds come with the first ball" : "The odds come with the ball", w / 2, (y0 + y1) / 2 + 6);
  }
}

const place = (v, [plus, minus], unit, digits = 1) => (abs(v) < 1e-9 ? (unit ? "straight" : "middle") : `${abs(v).toFixed(digits)}${unit} ${v > 0 ? plus : minus}`);
const words = (n) => ["no pins", "one pin"][n] ?? `${n} pins`;
/** What the ball did, once it has been found. */
function said({ kind, pin, n, before }, split) {
  if (kind === "left" || kind === "right") return `Gutter ball: this time it was found in the ${kind} gutter.`;
  if (kind === "through") return "It slipped between the pins without touching one.";
  if (kind === "back") return "It came back up the lane, turned round by the pins without touching one.";
  if (split) return n === 2 ? `Found at pin ${called(pin)}, which slid right across the lane and took the other with it. That is a split picked up.` : `The wave went to both corners. The particle was found at pin ${called(pin)}, so the other one still stands.`;
  if (n === 10) return `Strike! It was found at pin ${called(pin)}, and that was enough for all ten.`;
  if (n === before) return `Found at pin ${called(pin)}, and everything that was left went down.`;
  return `It was found at pin ${called(pin)}. ${n === 1 ? "That one fell and touched no other." : `That one took ${n - 1 === 1 ? "one other" : `${n - 1} others`} with it.`}`;
}

const bowling = define({
  name: "bowling",
  title: "Wavefunction bowling",
  tab: "Bowling",
  shape: "full",
  kind: "games",
  line: "A wave rolls at ten pins, goes round all of them, and one touch decides which ones fall.",
  thumb: { from: 0.4, to: 8.4, seconds: 7 },
  params: {
    play: choice("Play", [["game", "A game"], ["split", "7–10 split"]], "game"),
    aim: range("Aim", [-12, 12, 0.25], 0, { text: (v) => place(v, ["left", "right"], "°") }),
    stand: range("Where you stand", [-4, 4, 0.1], 0, { text: (v) => place(v, ["left", "right"], "") }),
    waist: range("Width of the wave at the pins", [0.4, 2.2, 0.1], 0.9, { as: "width", text: (v) => v.toFixed(1) }),
    speed: range("Speed", [5, 8, 0.1], 6.5, { text: (v) => v.toFixed(1) }),
    spin: choice("Spin", [["none", "None"], ["left", "Hooks left"], ["right", "Hooks right"], ["both", "Both at once"]], "none"),
    bounce: range("Bounce between the pins", [0, 1, 0.05], BODIES.bounce, { advanced: true, text: (v) => v.toFixed(2), note: "After the touch the pins are ordinary bodies. At 0 they stop dead against each other, and at 1 no speed is lost." }),
  },
  clock: { unit: "s", step: 0.25, most: 0.12, pace: () => 1 },
  still: 2,
  heavy: true,
  simulate: (params, { random }) => new Game(params, { random }),
  readings: ({ balls, touched, tries, made }) => ({ score: score(balls).score, balls: balls.length, touched, tries, made }),
  again: { label: "New game", act: "newGame", play: false },
  buttons: [{ label: "Bowl", act: "bowl", main: true, play: true, off: ({ phase, warm }) => phase === "roll" && !warm }],
  pictures: {
    stage: surface(scene, {
      lines: 4,
      above: true,
      hand,
      home: (aspect) => (aspect > 1 ? { yaw: -PI / 2 + 0.16, pitch: 0.3, above: 0 } : { yaw: -PI / 2, pitch: 0.55, above: -PI / 2 }),
      hint: "Press on the lane to aim, or drag the ball.",
      label: "A bowling lane with ten glass pins and a wave rolling towards them. Press on the lane to aim, or on the ball to move it. Left and right arrows aim, Enter bowls.",
      flatLabel: "A bowling lane from above, with ten pins and a wave rolling towards them. Press on the lane to aim, or on the ball to move it. Left and right arrows aim, Enter bowls.",
      flatNotice: "No WebGL 2 in this browser, so this is the view from above.",
    }),
    chart: canvas(sheet, { label: "The score sheet, and the computed chance of each number of pins for the last ball" }),
  },
  sound: {
    needed: true,
    says: "A knock for each pin at the moment it begins to fall, higher for the pins at the back. The first one is the touch that settles everything. A dull thud is a ball that touched none, and three rising notes are for clearing the lane.",
    hear: ({ frame }, { frame: was }) => {
      const up = new Set(was.phase === "roll" || was.phase === "fall" ? was.pins.filter(({ lean }) => lean === 0).map(({ pin }) => pin) : []);
      const fell = frame.pins.filter(({ pin, lean }) => lean > 0 && up.has(pin));
      const out = fell.map(({ pin }, i) => ({ body: "knock", pitch: 520 + 45 * PINS[pin][0], side: -PINS[pin][1] / 6, loud: 0.34, after: 0.006 * i }));
      const now = (phase) => frame.phase === phase && was.phase !== phase;
      if (now("roll") || (frame.phase === "roll" && was.warm && !frame.warm)) out.push({ body: "knock", pitch: 130, seconds: 0.35, loud: 0.3 });
      if (now("fall") && frame.result.n === 0) out.push({ body: "knock", pitch: 90, to: 60, seconds: 0.5, loud: 0.4 });
      if (now("rest") && frame.result.n && frame.result.n === frame.result.before) out.push(...inTurn([523, 659, 784], { loud: 0.2, seconds: 0.7 }));
      return out;
    },
  },
  presets: {
    Straight: { play: "game", aim: 0, stand: 0, spin: "none", waist: 0.9 },
    "Into the pocket": { play: "game", aim: 0, stand: -2.6, spin: "left", waist: 0.7 },
    "Both corners": { play: "split", aim: 0, stand: 0, spin: "both", waist: 0.9 },
  },
  words: [
    STORY,
    "The wave goes round and between the pins, and the number over each one is the chance that it was touched first. When the wave has passed, one touch is drawn from those chances. From there on the pins fall like ordinary pins.",
    "Press on the lane to aim, or on the ball to move it. A wave that is narrow at the pins has to start out wide, and then the gutters take their share.",
  ],
  tell: (frame, params, say) => {
    const { warm, phase, balls, result, touched, width, tries, made } = frame;
    const split = params.play === "split";
    const { score: total, frame: at, ball, over } = score(balls);
    const any = touched.reduce((s, v) => s + v, 0);
    return {
      story: phase === "aim"
        ? over ? `That was the tenth frame. You finished on ${total}.` : split ? "Pins 7 and 10, as far apart as they get. Set your ball and press Bowl." : `Frame ${at}, ball ${ball}. Set your ball and press Bowl.`
        : phase === "roll"
          ? warm ? "This is a warm-up ball. Change anything you like, then press Bowl to start your game." : params.spin === "both" ? "One ball, hooking left and right at once." : "One ball, on every way through the pins at once."
          : said(result, split),
      figure: split ? [warm ? "–" : `${made} of ${tries}`, "splits picked up"] : [warm ? "–" : String(total), warm ? "your score, once you bowl" : over ? "final score" : "points so far"],
      key: "Bars: the computed chance of each number of pins. White: what this ball did.",
      rows: [
        ["Chance that it touched a pin", phase === "aim" ? "–" : percent(any)],
        ["Pins to expect", result ? result.odds.reduce((s, p, n) => s + p * n, 0).toFixed(1) : null],
        ["This ball", result ? words(result.n) : "–"],
        [`Width when thrown, ${say.called("width")}`, say.as("width", width).toFixed(1)],
      ],
    };
  },
  notes: [
    ["What is quantum here", "The ball, up to its first touch. Its wave obeys the Schrödinger equation in two dimensions on 32,768 points, and each pin and each gutter soaks up what reaches it, as a detector does. The draw from those chances is the measurement. Asking the pins at once instead of at the end would change no chance."],
    ["Where the game takes a liberty", "A particle that light would not topple anything. After the touch the ball is an ordinary one of 4.3 pin masses, at the place and in the direction in which the wave flowed into that pin, and ball and pins are discs that slide and bounce. A falling pin reaches further than its foot."],
    ["Narrow here, wide there", "The wave is thrown like a focused beam: narrowest at the head pin, and wider before it by the usual law of a Gaussian packet. The setting is the width there, as the standard deviation of |ψ|²."],
    COLOUR,
    ["Spin", "The ball has spin $\\tfrac12$ on a lane with a magnetic gradient, so spin up is pushed left and spin down right, as in a Stern–Gerlach magnet. Both at once is two waves that do not interfere, because the spin tells them apart. Where they overlap, the picture shows the size of both in the colour of the larger."],
    ["The lane", "Pins stand 3 units apart, as real ones stand 12 inches, and the lane is as wide as a real one beside them but much shorter. The ball is small enough to pass between two pins. Scores follow the usual rules."],
  ],
});
export default bowling;
