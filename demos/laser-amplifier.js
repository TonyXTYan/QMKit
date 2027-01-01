// Amplify light: send a pulse of a few photons through pumped atoms and see it grow, run the atoms dry, and pick up noise on the way. The physics is in parts/amplify.js, and
// docs/laser-amplifier.md derives what is shown.

import { axes, even, round as upTo } from "./kit/axes.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, disc, layer, polyline, polylines, stamps } from "./kit/draw.js";
import { gentle } from "./kit/gentle.js";
import { canvas } from "./kit/pictures.js";
import { Amplifier, FIELD, TOP, figure, gain, mean, odds, poisson, shoot, spill } from "./parts/amplify.js";
import { box, cut, label, packet, pane, shape } from "./parts/laser-view.js";

const { floor, log10, max, min, round } = Math;
const TICK = 1 / 30; // s
const KEEPS = 250; // dots

const how = (p) => ({ share: p.pump / 100, passes: p.passes, greedy: p.below === "take" });

const tally = () => ({ each: new Array(TOP + 1).fill(0), shots: 0, sum: 0, own: 0 });

export class Lab {
  t = 0;
  ticks = 0;
  idle = 0; // s since the last pulse was through
  dots = []; // [in, out, 1 if through rested atoms]
  // Two experiments, counted apart: the pulses in the picture find what the last one left and the pump has made good since, and those sent a hundred at a time each find rested atoms.
  seen = tally();
  rested = tally();
  last = null;
  skip = 0;
  #known = {};
  constructor(params, { random = Math.random } = {}) {
    this.random = random;
    this.p = params;
    this.amp = new Amplifier(how(params), random);
  }
  set(params, changed) {
    this.p = params;
    if (changed.some((k) => ["pump", "passes", "below"].includes(k))) {
      this.amp.p = how(params);
      this.dots = [];
    }
    if (changed.some((k) => ["pump", "passes", "below", "photons", "rest", "source"].includes(k))) this.#anew();
    return true;
  }
  #anew() {
    [this.seen, this.rested] = [tally(), tally()];
    this.skip = this.amp.pulses.filter((it) => !it.out).length; // those on their way still belong to the settings from before
  }
  #number() {
    const { p, random } = this;
    if (p.source !== "laser") return p.photons;
    const all = poisson(p.photons); // the numbers of a laser's light are those of rain
    let u = random();
    let n = 0;
    while (n < all.length - 1 && (u -= all[n]) >= 0) n++;
    return n;
  }
  /** A pulse now. */
  send() {
    if (this.amp.pulses.filter((it) => !it.out).length < 6) this.amp.send(this.#number());
    this.idle = 0;
  }
  /** A hundred pulses without watching them, each through atoms that the pump has had time for. */
  many() {
    for (let i = 0; i < 100; i++) {
      const n = this.#number();
      this.#count(this.rested, n, ...shoot(n, how(this.p), this.random));
    }
  }
  #count(to, into, out, own) {
    this.dots.push([into, out, to === this.rested ? 1 : 0]);
    if (this.dots.length > KEEPS) this.dots.shift();
    to.each[out]++;
    to.shots++;
    to.sum += out;
    to.own += own;
  }
  advance(by) {
    this.t += by;
    for (const last = floor(this.t / TICK + 1e-6); this.ticks < last; this.ticks++) {
      const { amp, p } = this;
      if (!amp.busy) {
        this.idle += TICK;
        if (p.auto === "on" && this.idle >= p.rest) this.send();
      }
      amp.step(TICK);
      for (const [into, out, own] of amp.shots.splice(0)) {
        this.last = [into, out, own];
        if (this.skip) { this.skip--; continue; }
        this.#count(this.seen, into, out, own);
      }
    }
  }
  #once(name, key, make) {
    if (this.#known[name]?.key !== key) this.#known[name] = { key, is: make() };
    return this.#known[name].is;
  }
  frame() {
    const say = ({ each, shots, sum, own }) => ({ each: each.slice(), shots, average: shots ? sum / shots : null, own: shots ? own / shots : null });
    const { p, amp } = this;
    const it = how(p);
    const key = JSON.stringify(it);
    const start = p.source === "laser" ? poisson(p.photons) : Array.from({ length: p.photons + 1 }, (_, n) => (n === p.photons ? 1 : 0));
    const g = gain(it.share, it.greedy);
    const chances = this.#once("odds", `${key} ${p.photons} ${p.source}`, () => odds(start, it));
    return {
      ...amp.frame(min((this.t - this.ticks * TICK) / TICK, 1)), dots: this.dots.slice(), seen: say(this.seen), rested: say(this.rested),
      last: this.last, gain: g, whole: g ** p.passes, noise: figure(g ** p.passes, spill(it.share, p.passes, it.greedy)), odds: chances, expects: chances.reduce((s, v, n) => s + v * n, 0),
      curve: this.#once("curve", key, () => Array.from({ length: FIELD.most + 1 }, (_, n) => [n, mean(n, it).out])), idle: this.idle,
    };
  }
}

// --- the picture ------------------------------------------------------------------------------------------------------------------
export function layout({ w, h: all, room = 0 }) {
  const slim = w < 620;
  const top = slim ? 26 : 34;
  const h = all - (room && room + 8); // the buttons lie over the foot of the picture
  const strip = [8, top, w - 16, round((h - top) * (slim ? 0.46 : 0.48))];
  const under = top + strip[3] + 14;
  const half = (w - 16 - 14) / 2;
  return { slim, strip, graphs: [[8, under, half, h - under - 4], [8 + half + 14, under, half, h - under - 4]] };
}
function draw(c, state) {
  const { frame: f, params: p, theme, keep } = state;
  const { graphs } = layout(state);
  drawStrip(c, state);
  c.font = `12px ${SANS}`;
  layer(c, { at: graphs[0], keep: (keep.first ??= {}), key: `${p.pump} ${p.passes} ${p.below}`, theme }, (on) => plain(on, state, graphs[0]));
  dots(c, state, graphs[0]);
  layer(c, { at: graphs[1], keep: (keep.second ??= {}), key: `${p.pump} ${p.passes} ${p.below} ${p.photons} ${p.source} ${p.rest} ${f.seen.shots} ${f.rested.shots}`, theme }, (on) => counts(on, state, graphs[1]));
}
function drawStrip(c, state) {
  const { frame: f, params: p, theme } = state;
  const { slim, strip: [x, y, w, h] } = layout(state);
  const [cool, light, green] = theme.apart;
  const X = (v) => x + v * w;
  const Y = (v) => y + 6 + v * (h - 12);
  const size = min(max(h / 34, 2.4), 5.2);
  const same = (name, half, key) => ({ half, key, keep: ((state.keep.stamps ??= {})[name] ??= {}), theme });
  box(c, x, y, w, h, 6, theme.well, theme.line, 1);
  cut(c, [x, y, w, h], () => {
    c.globalAlpha = 0.03 + (0.12 * f.lifted) / FIELD.atoms;
    shape(c, [[X(FIELD.from), y], [X(FIELD.to), y], [X(FIELD.to), y + h], [X(FIELD.from), y + h]], green, null);
    c.globalAlpha = 1;
    const [up, low] = [[], []];
    for (const [ax, ay, on, age, by] of f.atoms) {
      const at = [X(ax), Y(ay)];
      if (on && by !== 3 && age < 0.25) polyline(c, [[at[0], at[1] + 16 * (1 - age / 0.25) + size], [at[0], at[1] + size]], green, 1.4); // the pump
      if (by >= 2 && age < 0.45) { // light made it fall, or was taken
        const u = by === 2 ? age / 0.45 : 1 - age / 0.45;
        c.globalAlpha = 1 - age / 0.45;
        disc(c, ...at, size + 3 * size * u, null, light, 1.6);
        c.globalAlpha = 1;
      }
      (on ? up : low).push(at);
    }
    stamps(c, up, same("up", [size + 1, size + 1], size), (on, px, py) => disc(on, px, py, size, green));
    stamps(c, low, same("low", [size + 1, size + 1], size), (on, px, py) => disc(on, px, py, size * 0.8, null, theme.mid, 1.2));
    c.globalAlpha = 0.6;
    polylines(c, f.strays.map(([sx, sy, dx, dy, age]) => [[X(sx) + dx * age * 90, Y(sy) + dy * age * 90], [X(sx) + dx * (age * 90 + 9), Y(sy) + dy * (age * 90 + 9)]]), theme.soft, 1.2);
    c.globalAlpha = 1;
    // The mirrors that fold the way.
    for (const [wall, on] of [[FIELD.front, p.passes > 1], [FIELD.back, p.passes > 2]]) {
      if (!on) continue;
      const side = wall > 0.5 ? 0 : -5;
      shape(c, [[X(wall) + side, y + 4], [X(wall) + side + 5, y + 4], [X(wall) + side + 5, y + h - 4], [X(wall) + side, y + h - 4]], theme.strong, null);
    }
    const [long, high] = [slim ? 9 : 12, min(h * 0.03, 5)];
    for (const it of f.pulses) {
      const [at, way] = it.at;
      for (const [own, colour] of [[1, light], [0, cool]]) {
        const list = it.photons.filter((q) => q[2] === own).map(([py, dx]) => [X(at + dx), Y(py)]);
        stamps(c, list, same(`photon ${way} ${own}`, [long + 7, high + 5], `${long} ${high}`), (on, px, py) => polylines(on, packet(px, py, long, high, way), colour, 1.5));
      }
    }
  });
  // How many there are, over each pulse.
  const big = `600 ${slim ? 14 : 18}px ${SANS}`;
  for (const it of f.pulses) {
    const px = min(max(X(it.at[0]), x + 14), x + w - 14);
    label(c, theme, String(it.photons.length), px, y - 7, { align: "center", style: light, font: big });
  }
  if (!f.pulses.length && f.last) label(c, theme, `${f.last[0]} in, ${f.last[1]} out`, x + w / 2, y - 8, { align: "center", style: light, font: big });
  const small = { style: theme.soft, font: `${slim ? 11 : 12}px ${SANS}` };
  label(c, theme, `${f.lifted} of ${FIELD.atoms} lifted`, x + (p.passes > 2 ? FIELD.back * w + 6 : 8), y + h - 9, small);
  if (state.hands) label(c, theme, "tap for a pulse", p.passes > 1 ? X(FIELD.front) - 6 : x + w - 8, y + h - 9, { ...small, align: "right" });
}
/** The frame of a graph of out against in. */
function room(c, theme, at, f) {
  const [x, y, w, h] = pane(c, theme, at, "Photons out, against photons in");
  const top = max(upTo(max(...f.curve.map(([, v]) => v)) * 1.15), 10);
  return { frame: [x, y, w, h], top, X: (n) => x + (n / FIELD.most) * w, Y: (v) => y + h - (v / top) * h };
}
function plain(c, { frame: f, theme }, at) {
  const { frame, top, X, Y } = room(c, theme, at, f);
  axes(c, theme, frame, { bottom: { at: X, ticks: even(0, FIELD.most, 4), name: "Photons in" }, left: { at: Y, ticks: even(0, top, 4) } });
  cut(c, frame, () => {
    const c0 = f.curve[0][1];
    polyline(c, [[X(0), Y(c0)], [X(FIELD.most), Y(c0 + f.whole * FIELD.most)]], theme.soft, 1.4, [4, 4]);
    polyline(c, f.curve.map(([n, v]) => [X(n), Y(v)]), theme.strong, 2);
  });
  c.font = `12px ${SANS}`;
}
function dots(c, { frame: f, theme, keep }, at) {
  const { frame, X, Y } = room({ ...nothing }, theme, at, f);
  cut(c, frame, () => {
    c.globalAlpha = 0.5;
    for (const kind of [1, 0]) {
      const list = f.dots.map(([n, v, k], i) => [X(n) + ((i * 7) % 9) - 4, Y(v), k]).filter((it) => it[2] === kind);
      stamps(c, list, { half: [4, 4], key: kind, keep: ((keep.dots ??= [])[kind] ??= {}), theme }, (on, x, y) => disc(on, x, y, 2.6, theme.apart[kind ? 2 : 1]));
    }
    c.globalAlpha = 1;
    const last = f.dots.at(-1);
    if (last && !last[2]) disc(c, X(last[0]) + (((f.dots.length - 1) * 7) % 9) - 4, Y(last[1]), 4.5, theme.apart[1], theme.strong, 1.2);
  });
}
const nothing = { fillText() {} }; // to ask for the room and draw nothing
function counts(c, { frame: f, theme }, at) {
  const frame = pane(c, theme, at, at[2] < 260 ? "How often each came out" : "How often each number came out");
  const [x, y, w, h] = frame;
  let far = f.odds.length - 1;
  while (far > 8 && f.odds[far] < 2e-4) far--;
  const end = max(upTo(far * 1.02), 10);
  const wide = max(round(end / 40), 1); // numbers to a bar
  const [seen, rested, lines] = [[], [], []];
  for (let n = 0; n < end; n += wide) {
    const all = (list) => { let s = 0; for (let k = n; k < n + wide; k++) s += list[k] ?? 0; return s; };
    seen.push(f.seen.shots ? all(f.seen.each) / f.seen.shots : 0);
    rested.push(f.rested.shots ? all(f.rested.each) / f.rested.shots : 0);
    lines.push(all(f.odds));
  }
  const most = max(...lines) * 1.5;
  const X = (n) => x + (n / end) * w;
  const Y = (v) => y + h - (min(v, 1.05 * most) / most) * h;
  axes(c, theme, frame, { bottom: { at: X, ticks: even(0, end, 4), name: "Photons out" }, left: { at: (v) => Y(v / 100), ticks: even(0, most * 100, 3).map(([v, s]) => [v, `${s}%`]) } });
  cut(c, frame, () => {
    const bar = (i, v, colour, a, b) => { if (v) shape(c, [[X((i + a) * wide), Y(0)], [X((i + a) * wide), Y(v)], [X((i + b) * wide), Y(v)], [X((i + b) * wide), Y(0)]], colour, null); };
    c.globalAlpha = 0.6;
    rested.forEach((v, i) => bar(i, v, theme.apart[2], 0.04, 0.96));
    c.globalAlpha = 0.85;
    seen.forEach((v, i) => bar(i, v, theme.apart[1], ...(f.rested.shots ? [0.3, 0.7] : [0.04, 0.96])));
    c.globalAlpha = 1;
    // A few pulses can pile up higher than the graph reaches. An arrow says so.
    for (const list of [rested, seen]) list.forEach((v, i) => { if (v > most) { const px = X((i + 0.5) * wide); shape(c, [[px - 5, y + 9], [px, y + 2], [px + 5, y + 9]], theme.strong, null); } });
    polyline(c, lines.flatMap((v, i) => [[X(i * wide), Y(v)], [X((i + 1) * wide), Y(v)]]), theme.strong, 1.8);
  });
  const small = at[2] < 260;
  const lines_ = [[small ? "worked out" : "worked out, for rested atoms", theme.strong], ...(f.seen.shots ? [[small ? `${f.seen.shots} seen` : `${f.seen.shots} pulse${f.seen.shots === 1 ? "" : "s"} seen`, theme.apart[1]]] : []), ...(f.rested.shots ? [[small ? `${f.rested.shots} at once` : `${f.rested.shots} at once, rested atoms`, theme.apart[2]]] : [])];
  const left = f.expects > 0.55 * end;
  lines_.forEach(([words, style], i) => label(c, theme, words, left ? x + 6 : x + w - 6, y + 15 + 15 * i, { style, align: left ? "left" : "right", font: `${small ? 11 : 12}px ${SANS}` }));
}

// --- in words ---------------------------------------------------------------------------------------------------------------------
const digits = (v, n = 2) => String(+v.toPrecision(n));
export function advice(f, p) {
  const greedy = p.below === "take";
  if (greedy && p.pump < 50) return "Atoms that are not lifted take light here, and there are more of them. So the pulse shrinks. Lift more than half: that is why some lasers need such a strong pump.";
  if (greedy && p.pump === 50) return "Just as many atoms give light as take it. The glass is clear, and nothing is gained.";
  if (p.pump === 0) return "No atom is lifted, so nothing happens to the light.";
  if (p.photons === 0) return "Nothing goes in, and light comes out. Lifted atoms also fall by themselves, and what falls into the beam early grows like everything else.";
  if (p.rest < 0.9 && p.auto === "on" && f.whole * p.photons > 20) return "The pulses come so fast that the pump has no time to lift the atoms again. They find fewer lifted atoms than the line is worked out for, so the dots fall below it.";
  if (f.expects < 0.5 * (p.photons + 1) * f.whole) return `Weak light would grow ${digits(f.whole)} times. This pulse takes so many of the lifted atoms that little is left for its last photons: the amplifier is saturated.${p.passes > 1 ? " Another pass finds nearly nothing." : " It wastes little, which is why the last amplifier in a row is run like this."}`;
  if (p.photons <= 3) return "So few photons go in that chance rules: one pulse comes out strong, the next weak. No amplifier can make sure copies of single photons.";
  return `Each photon makes about ${digits(f.whole)}. The dots scatter about the line, because every atom falls by chance.`;
}

const onStrip = (at, state) => {
  const { strip: [x, y, w, h] } = layout(state);
  return at.x >= x && at.x <= x + w && at.y >= y && at.y <= y + h;
};

export default define({
  name: "laser-amplifier",
  title: "Amplify light",
  tab: "Amplify light",
  kind: "games",
  line: "Send a few photons through pumped atoms, and watch them become many.",
  thumb: { from: 0, to: 12, seconds: 8, width: 640, params: { photons: 3, rest: 0.6 } },
  params: {
    pump: range("Atoms that the pump lifts", [0, 95, 1], 50, { text: (v) => `${v}%` }),
    photons: range("Photons in a pulse", [0, FIELD.most, 1], 3, { whole: true, text: String }),
    passes: choice("Ways through the atoms", [[1, "One"], [2, "Two"], [3, "Three"], [4, "Four"]], 1, { whole: true }),
    below: choice("Atoms that are not lifted", [["pass", "Let light by"], ["take", "Take light"]], "pass"),
    rest: range("Rest between pulses", [0.1, 8, 0.1], 2.5, { log: true, text: (v) => `${digits(v)} s`, off: (p) => p.auto === "off" }),
    auto: choice("Pulses come", [["on", "By themselves"], ["off", "When you tap"]], "on"),
    source: choice("The number in a pulse", [["exact", "Is always the same"], ["laser", "Varies, as from a laser"]], "exact", { advanced: true, note: "The light of a laser has no sure number of photons. It scatters by the root of its mean." }),
  },
  presets: {
    "Three photons in": { pump: 50, photons: 3, passes: 1, below: "pass", rest: 2.5 },
    "Nothing in, light out": { pump: 70, photons: 0, passes: 1, below: "pass", rest: 2.5 },
    "A strong pulse empties it": { pump: 60, photons: 35, passes: 1, below: "pass", rest: 3 },
    "No time to recover": { pump: 60, photons: 12, passes: 1, below: "pass", rest: 0.3 },
    "Four ways through": { pump: 25, photons: 2, passes: 4, below: "pass", rest: 2.5 },
    "Too little pump, and it swallows light": { pump: 35, photons: 30, passes: 1, below: "take", rest: 2.5 },
  },
  oneRow: true,
  buttons: [{ label: "Send a pulse", act: "send", main: true, play: true }, { label: "100 at once", act: "many" }],
  clock: { unit: "s", pace: () => 1, step: 0.5, rest: null },
  still: 14,
  shape: "desk",
  backends: ["js"],
  simulate: (p, { random }) => new Lab(p, { random }),
  readings: (f) => ({ gain: f.whole, expected: f.expects, average: f.seen.average, shots: f.seen.shots, averageRested: f.rested.average, shotsRested: f.rested.shots, lifted: f.lifted, noiseFigure: f.noise }),
  pictures: {
    stage: canvas(draw, {
      hand: gentle({
        cursor: "pointer",
        down(at, state, view) {
          if (!onStrip(at, state)) return false;
          view.act("send");
          return true;
        },
        key(name, state, view) {
          if (name !== "Enter") return false;
          view.act("send");
          return true;
        },
      }, { takes: onStrip }),
      hint: "Press the atoms to send a pulse.",
      label: "Pumped atoms in a row, with pulses of photons that run through them from the left and grow. Below, how many photons came out against how many went in, and how often each number came out. The Enter key sends a pulse.",
    }),
  },
  words: [
    "Tap the atoms to send a pulse. The number over it counts its photons.",
    STORY,
    "Orange photons descend from those that were sent. Blue ones descend from an atom that fell by itself: they are noise.",
  ],
  tell: (f, p) => ({
    figure: [`×${digits(f.whole, f.whole < 100 ? 2 : 3)}`, "for weak light"],
    story: advice(f, p),
    rows: [
      ["Rested atoms give, on average", f.expects.toFixed(1)], ["Pulses seen, on average", f.seen.shots ? `${f.seen.average.toFixed(1)}, of ${f.seen.shots}` : "none yet"],
      ...(f.rested.shots ? [["Sent at once, on average", `${f.rested.average.toFixed(1)}, of ${f.rested.shots}`]] : []),
      ["Of the pulses seen, noise", f.seen.average ? `${(100 * (1 - f.seen.own / f.seen.average)).toFixed(0)}%` : "nothing yet"],
      ["Taken of what rested atoms hold", f.lifted + f.expects > 0 && p.pump ? `${(100 * max(f.expects - p.photons, 0) / (FIELD.atoms * p.pump / 100)).toFixed(0)}%` : "nothing"],
      ["Noise figure, for a weak laser beam", `${(10 * log10(f.noise)).toFixed(1)} dB`],
    ],
  }),
  notes: [
    ["One becomes two", "A photon that passes a lifted atom can make it fall. The atom then gives a photon like the first: the same colour, the same direction, in step. Now two go on, and each can do the same. So the light grows by the same factor for each stretch of the way."],
    ["Running dry", "Each photon that is gained costs a lifted atom. A weak pulse hardly touches the store. A strong one empties it, and then it grows no more than by what was there. Between pulses the pump fills it again."],
    ["Why it has to be noisy", "A lifted atom also falls by itself, into the same beam as readily as if one more photon were there. Those photons grow along with the rest. If an amplifier had no such noise, it could copy a single photon exactly, which quantum mechanics rules out. An amplifier like this one, which treats all phases of the light alike, makes the signal to noise of a laser beam worse. Where the gain is strong that is a factor of two, or 3 dB, even at its best. One that amplifies only one phase and shrinks the other can do without, and pays with the phase it shrinks."],
    ["What is real and what is not", "The rules are those of one mode of light and of atoms with two levels that count. The numbers are a toy's: 144 atoms with a chance of 3.5% each, where a real rod has some $10^{18}$ atoms and a far smaller chance. A real pulse is through in nanoseconds, while the pump takes a fraction of a millisecond. So the pump stands still here as long as a pulse is inside."],
  ],
});
