// The Higgs field: a symmetry that the equation has and the world hides. The field φ is a point in a plane at each place, and its energy has the shape of a hat: as low all along the brim,
// and higher in the middle. When it is hot φ shakes about the middle. As it cools down it has to go somewhere, and each region picks a direction by chance.
//
// The map is a picture of that, with φ, its size v and a rubbing that takes the heat away, in units of their own. What the particles weigh is the real thing: v is 246 GeV when it is
// cold, and each mass goes as the size of φ. How the size falls as it gets hot is the simplest estimate, v² = 1 − T²/T₀², with T₀ = 160 GeV.
// A tipped hat has one lowest point, a little further out, and then that is the size.

import { disc, pixels, polyline } from "../kit/draw.js";
import { HUES, hues, level } from "../kit/plain.js";
import { Steps, fitting, since, words } from "./glide.js";
import { drawSheet, say } from "./law-sheet.js";
import { lay } from "./pair-view.js";
import { nameOf, particle } from "./standard-model.js";

const { PI, atan2, cos, exp, hypot, max, min, round, sin, sqrt } = Math;
export const N = 48;
const STEP = 1 / 40;
const [SPREAD, DEEP, RUB] = [9, 10, 1.1]; // how strongly neighbours pull, how deep the hat is, how fast a swing dies away
export const HOT = 160; // GeV
const TIP = 3; // how steep a hat is that is tipped all the way
/** What the brim's radius squared is at a temperature. Below nought the hat is a bowl. */
const brim = (T) => 1 - (T / HOT) ** 2;
/** The hat: how much energy the field has at a point of it, up to a constant. The motion, the size and the picture all go by this one. */
export const energyAt = (re, im, T, tip) => (DEEP / 4) * (re * re + im * im - brim(T)) ** 2 - TIP * tip * re;
/** Where the field comes to rest: the lowest point of the hat, which a tip moves outwards. DEEP (r² − brim) r = TIP · tip */
export function sizeAt(T, tip = 0) {
  const [g, q] = [brim(T), (TIP * tip) / DEEP];
  if (!q) return sqrt(max(0, g));
  let r = 2; // beyond it, so that Newton's steps come down to it
  for (let i = 0; i < 30; i++) r -= (r * (r * r - g) - q) / (3 * r * r - g);
  return r;
}
/** Who runs the race, with the mass each has when it is cold, in GeV. */
export const RUNNERS = [["A", 0], ["g", 0], ["e", particle("e").mass], ["b", particle("b").mass], ["W+", particle("W").mass], ["Z", particle("Z").mass], ["t", particle("t").mass]].map(([id, m]) => ({ id, m, name: nameOf(id) }));
export const speedOf = (m, E) => (m >= E ? null : sqrt(1 - (m / E) ** 2));

export class Hat {
  t = 0;
  #n = 0;
  #steps = new Steps(STEP);
  constructor(params, { random }) {
    this.params = params;
    this.random = random;
    this.re = Float64Array.from({ length: N * N }, () => 0.02 * (random() - 0.5));
    this.im = Float64Array.from({ length: N * N }, () => 0.02 * (random() - 0.5));
    [this.vr, this.vi, this.fr, this.fi] = [0, 1, 2, 3].map(() => new Float64Array(N * N));
    this.heat = params.heat;
    this.size = sizeAt(this.heat, params.tip);
    this.race();
    this.seen = { tip: since(null, params.tip > 0, -Infinity), kept: since(null, !params.tip, -Infinity) };
  }
  advance(by) {
    const to = this.#n + this.#steps.due(by);
    const { re, im, vr, vi, fr, fi, random, params: { tip } } = this;
    while (this.#n < to) {
      this.heat += (this.params.heat - this.heat) * (1 - exp(-STEP / 0.5));
      const goal = brim(this.heat);
      const shake = 0.5 * sqrt(this.heat / HOT) * sqrt(STEP);
      for (let j = 0; j < N; j++) for (let i = 0; i < N; i++) {
        const q = j * N + i;
        const [l, r, u, d] = [j * N + ((i + N - 1) % N), j * N + ((i + 1) % N), ((j + N - 1) % N) * N + i, ((j + 1) % N) * N + i];
        const pull = DEEP * (re[q] * re[q] + im[q] * im[q] - goal);
        fr[q] = SPREAD * (re[l] + re[r] + re[u] + re[d] - 4 * re[q]) - pull * re[q] + TIP * tip;
        fi[q] = SPREAD * (im[l] + im[r] + im[u] + im[d] - 4 * im[q]) - pull * im[q];
      }
      const slow = 1 - RUB * STEP;
      for (let q = 0; q < N * N; q++) {
        vr[q] = slow * vr[q] + STEP * fr[q] + shake * (random() + random() - 1) * 2.4;
        vi[q] = slow * vi[q] + STEP * fi[q] + shake * (random() + random() - 1) * 2.4;
        re[q] += STEP * vr[q];
        im[q] += STEP * vi[q];
      }
      this.size = sizeAt(this.heat, tip);
      if (this.at[0] < 1) this.at = this.at.map((x, k) => min(1, x + 0.24 * (speedOf(RUNNERS[k].m * this.size, this.params.energy) ?? 0) * STEP));
      else if ((this.rest += STEP) > 1.6) this.race(); // light is there: a look at who is behind, and again
      this.t = ++this.#n * STEP;
    }
  }
  /** All of them to the start again. */
  race() {
    this.rest = 0;
    this.at = RUNNERS.map(() => 0);
  }
  set(params) {
    if (params.chapter !== this.params.chapter) return false;
    if (params.energy !== this.params.energy) this.race();
    this.params = params;
    const when = this.t === 0 ? -Infinity : this.t;
    if (this.t === 0) [this.heat, this.size] = [params.heat, sizeAt(params.heat, params.tip)];
    this.seen = { tip: since(this.seen.tip, params.tip > 0, when), kept: since(this.seen.kept, !params.tip, when) };
    return true;
  }
  frame() {
    const { t, size, heat, seen, params: { energy, tip } } = this;
    const [re, im] = [this.re, this.im].map((v) => Float32Array.from(v));
    let [x, y, all] = [0, 0, 0];
    for (let q = 0; q < N * N; q++) {
      x += re[q];
      y += im[q];
      all += hypot(re[q], im[q]);
    }
    return { chapter: "hidden", t, size, heat, energy, tip, seen, re, im, agree: all ? hypot(x, y) / all : 0, at: [...this.at], masses: RUNNERS.map(({ m }) => m * size), spare: [re, im] };
  }
}

// --- the picture -----------------------------------------------------------------------------------------------------------------
export function sheet(c, box, theme, { seen, t, size }) {
  const row = (id, i, it) => ({ id, i, called: id, minus: true, pair: false, guilty: false, pieces: [], change: null, left: null, there: true, age: Infinity, since: Infinity, ...it });
  const change = { minus: false, words: say("ε [Im] φ") };
  const age = t - seen.tip.at;
  const columns = [row("motion", 0, { minus: false, words: say("|∇φ − igWφ|²") }), row("the hat", 1, { words: say("λ(|φ|² − v²/2)²") }), row("masses of matter", 2, { words: say("yφψ\u0304ψ") })];
  if (seen.tip.is || age < 0.8) columns.push(row("a tipped hat", 3, { minus: false, words: say("ε [Re] φ"), guilty: true, change: { ...change, minus: true }, left: { ...change, minus: true }, there: seen.tip.is, age, since: age }));
  const kept = seen.kept.is;
  drawSheet(c, box, theme, {
    columns, lit: ["φ"], rate: false, quantity: say("δℒ"), kept, age: t - seen.kept.at,
    ask: "Turn φ round the hat, and the matter with it: each term changes by", adds: "Added up, that is how much the Lagrangian notices",
    says: kept ? (size > 0.02 ? "the equation has the symmetry, and the cold world hides it" : "and in the heat the world shows it too") : "now one direction is better than the others",
    made: say(`M_W = ½gv = [${(particle("W").mass * size).toFixed(1)} GeV],   v = [${(246.22 * size).toFixed(0)} GeV]`),
  });
}
/** φ at each place, its direction on the brim as a hue. */
function map(c, [x, y, s], theme, { re, im }, keep) {
  const strength = theme.light ? 0.88 : 1;
  pixels(c, {
    width: N, height: N, at: [x, y, s, s], keep,
    fill: (out) => {
      for (let q = 0, o = 0; q < N * N; q++, o += 4) {
        const shown = 1 - exp(-2.2 * (re[q] ** 2 + im[q] ** 2));
        const hue = 3 * ((round((atan2(im[q], re[q]) * HUES) / (2 * PI)) + HUES) % HUES);
        for (let k = 0; k < 3; k++) out[o + k] = level((1 - shown) * theme.ground[k] + hues[hue + k] * strength * shown);
        out[o + 3] = 255;
      }
    },
  });
  polyline(c, [[x, y], [x + s, y], [x + s, y + s], [x, y + s], [x, y]], theme.rule, 1);
}
const css = (theme, angle) => { // a hue of the map as a colour for a dot
  const hue = 3 * ((round((angle * HUES) / (2 * PI)) + HUES) % HUES);
  return `rgb(${[0, 1, 2].map((k) => level(hues[hue + k] * (theme.light ? 0.75 : 1))).join(" ")})`;
};
/** The hat, seen from above at a slant, with a dot for φ at each of some places. */
function hat(c, [x, y, s], theme, { re, im, heat, tip }) {
  const goal = brim(heat);
  const high = (u, v) => 0.22 * energyAt(u, v, heat, tip) - 0.19;
  const [cx, cy, k] = [x + s / 2, y + 0.55 * s, 0.33 * s];
  const spot = (u, v) => [cx + u * k, cy + 0.42 * v * k - 0.62 * k * min(high(u, v), 1.6)];
  c.save();
  c.beginPath();
  c.rect(x, y, s, s);
  c.clip();
  const R = max(sqrt(max(0, goal)) + 0.42, 0.9);
  for (let i = 0; i <= 7; i++) {
    const r = (R * (i + 0.3)) / 7.3;
    polyline(c, Array.from({ length: 49 }, (_, j) => spot(r * cos((j * PI) / 24), r * sin((j * PI) / 24))), theme.rule, 1);
  }
  for (let j = 0; j < 16; j++) polyline(c, Array.from({ length: 12 }, (_, i) => spot(((R * i) / 11) * cos((j * PI) / 8), ((R * i) / 11) * sin((j * PI) / 8))), theme.line, 1);
  if (goal > 0.05) polyline(c, Array.from({ length: 49 }, (_, j) => spot(sqrt(goal) * cos((j * PI) / 24), sqrt(goal) * sin((j * PI) / 24))), theme.soft, 1.5);
  for (let j = 3; j < N; j += 6) for (let i = 3; i < N; i += 6) {
    const q = j * N + i;
    disc(c, ...spot(re[q], -im[q]), max(2.4, s / 70), css(theme, atan2(im[q], re[q])), theme.paper, 0.8);
  }
  c.restore();
  polyline(c, [[x, y], [x + s, y], [x + s, y + s], [x, y + s], [x, y]], theme.rule, 1);
}
/** All with the same energy: who has no mass runs at the speed of light. */
export function course(c, [x, y, w, h], theme, { at, masses, energy }) {
  const small = w < 260;
  const top = y + 20;
  const lane = min(34, (h - 22) / RUNNERS.length);
  const size = min(small ? 10 : 12, 0.82 * lane);
  words(c, fitting(c, [`A race, ${energy} GeV each`, `Race, ${energy} GeV`], w, small ? 11 : 13), x, y + 11, theme.ink, small ? 11 : 13);
  const [name, mass] = [small ? 26 : 34, small ? 0 : 66];
  const long = w - name - mass - 8;
  RUNNERS.forEach((it, k) => {
    const mid = top + (k + 0.5) * lane;
    words(c, it.name, x, mid + 4, theme.ink, size + 1);
    const v = speedOf(masses[k], energy);
    polyline(c, [[x + name, mid], [x + name + long, mid]], theme.line, 1);
    if (v === null) words(c, "too little energy", x + name + 4, mid + 4, theme.soft, size - 1);
    else {
      const px = x + name + at[k] * long;
      for (let i = 1; i < 5; i++) if (px - i * 7 > x + name) disc(c, px - i * 7, mid, 1.6, theme.rule);
      disc(c, px, mid, min(6, 0.3 * lane), masses[k] < 1e-9 ? theme.apart[0] : theme.strong);
    }
    if (mass) words(c, masses[k] === 0 ? "no mass" : masses[k] < 0.01 ? `${(1000 * masses[k]).toFixed(2)} MeV` : `${masses[k].toFixed(1)} GeV`, x + w, mid + 4, masses[k] < 1e-9 ? theme.apart[0] : theme.soft, size, "right");
  });
}
export function draw(c, state) {
  const { frame, theme, keep } = state;
  const its = lay(state);
  sheet(c, its.law, theme, frame);
  const s = its.one[2];
  const size = its.line < 16 ? 10 : s < 210 ? 11 : 13;
  words(c, s < 210 ? "The Higgs field" : "The Higgs field in space", its.one[0], its.one[1] - 6, theme.ink, size);
  words(c, s < 210 ? "Where on the hat" : "Where on its hat it sits", its.two[0], its.two[1] - 6, theme.ink, size);
  if (s > 170) words(c, `${round(frame.heat)} GeV`, its.one[0] + s, its.one[1] - 6, theme.soft, size, "right");
  map(c, its.one, theme, frame, (keep.map ??= {}));
  hat(c, its.two, theme, frame);
  course(c, its.chart, theme, frame);
}
