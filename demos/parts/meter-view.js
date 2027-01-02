// The picture of demos/quantum-measurement.js. A pulse has a column for each stage, the atoms over the light, with the charts beside them. A current has its two
// readings side by side: pulse by pulse, and in the continuous limit.

import { frame as box, math, ticks, wide } from "./meter-axes.js";
import { fitting, pickFor, roomy } from "./meter-run.js";
import { lightOf, strongest } from "./meter.js";
import { Telling, ceiling } from "./telling.js";
import { css, phaseColour } from "../kit/colour.js";
import { disc, pixels, polyline } from "../kit/draw.js";
import { gentle } from "../kit/gentle.js";
import { Globe } from "../kit/globe.js";

const { PI, abs, max, min, round, sqrt } = Math;
// Above zero and below it, in linear light. Black, or the paper, is zero.
const SIGNS = [[1, 0.09, 0.06], [0.05, 0.27, 1]];
const signCss = (theme, k) => css(SIGNS[k], theme.light ? 0.7 : 1);
/** What each line is: the state itself, what a reading says, and Kalman's guess. */
const inks = (theme) => ({ state: theme.apart[0], reading: theme.apart[1], kalman: theme.apart[2] });
const encode = (v) => 255 * (v <= 0.0031308 ? 12.92 * v : 1.055 * min(v, 1) ** (1 / 2.4) - 0.055);
const SHADES = 4096;
/** Bytes for values from −1 to 1. The scale is the same for every state, so what fades on it has faded. */
function shades(theme) {
  const out = new Uint8ClampedArray((2 * SHADES + 1) * 3);
  for (let i = -SHADES; i <= SHADES; i++) {
    const hue = SIGNS[i < 0 ? 1 : 0];
    const a = min((abs(i) / SHADES) ** 0.85 * 1.05, 1);
    for (let k = 0; k < 3; k++) out[(i + SHADES) * 3 + k] = encode(theme.ground[k] * (1 - a) + hue[k] * a);
  }
  return out;
}

// --- a ball and a map ---------------------------------------------------------------------------------------------------------------------
function ball(c, { theme, angle, keep, ratio = 1 }, f, i, [x, y], r, size, name) {
  const it = new Globe(angle, [x, y], r);
  const map = f.balls[i];
  const own = (keep[`ball ${i}`] ??= {});
  if (own.map !== map) {
    own.map = map;
    own.turn = (own.turn ?? 0) + 1;
  }
  const { right, up, back } = it;
  const n = max(8, round(min(2 * r * min(ratio, 2), 300)));
  const { rows, columns } = f;
  const table = shades(theme);
  const paper = [0, 1, 2].map((k) => theme.tone(k, 0));
  pixels(c, { width: n, height: n, at: [x - r, y - r, 2 * r, 2 * r], keep: (own.skin ??= {}), key: [it.yaw, it.pitch, n, theme.name, own.turn].join(), fill: (out) => {
    for (let j = 0, q = 0; j < n; j++) {
      const b = 1 - (2 * j + 1) / n;
      for (let k = 0; k < n; k++, q += 4) {
        const a = (2 * k + 1) / n - 1;
        const rr = a * a + b * b;
        out[q] = paper[0];
        out[q + 1] = paper[1];
        out[q + 2] = paper[2];
        out[q + 3] = 255;
        if (rr >= 1) continue;
        const d = sqrt(1 - rr);
        const px = a * right[0] + b * up[0] + d * back[0], py = a * right[1] + b * up[1] + d * back[1], pz = b * up[2] + d * back[2];
        const u = (Math.acos(min(max(pz, -1), 1)) / PI) * (rows - 1);
        let v = (Math.atan2(py, px) / (2 * PI)) * columns;
        if (v < 0) v += columns;
        const [u0, v0] = [min(u | 0, rows - 2), (v | 0) % columns];
        const v1 = (v0 + 1) % columns;
        const [s, t] = [u - u0, v - (v | 0)];
        const w = (1 - s) * ((1 - t) * map[u0 * columns + v0] + t * map[u0 * columns + v1]) + s * ((1 - t) * map[(u0 + 1) * columns + v0] + t * map[(u0 + 1) * columns + v1]);
        const at = (round(min(max(w / 2, -1), 1) * SHADES) + SHADES) * 3;
        const edge = min(1, (1 - sqrt(rr)) * n * 0.5);
        const rim = (1 - d) ** 2 * 26 + 5; // so that an empty ball can be seen
        for (let m = 0; m < 3; m++) {
          const shade = theme.light ? table[at + m] - rim * 1.6 : table[at + m] + rim * (1 - table[at + m] / 255);
          out[q + m] = paper[m] + (shade - paper[m]) * edge;
        }
      }
    }
  } });
  it.circles(c, theme);
  for (const [what, p, gap] of [["x", [1, 0, 0], 1.16], ["y", [0, 1, 0], 1.16]]) {
    const [a, b] = it.put(p.map((v) => v * gap));
    math(c, what, a, b + size * 0.3, size, it.near(p) ? theme.ink : theme.bar, 0.5);
  }
  if (name) {
    const [a, b] = it.put([0, 0, 1]);
    math(c, "L", a, b - size * 0.3, size, theme.ink, 0.5);
    const [d, e] = it.put([0, 0, -1]);
    math(c, "R", d, e + size * 0.95, size, theme.ink, 0.5);
  }
  return it;
}
/** The splits that a picture of ρ goes over. What a reading of Jx fills says nothing of Jz, so there it is what the states themselves fill, to steps of five. */
export function splits(f) {
  const more = f.window.high - f.window.low > 60 ? 3 : 0;
  if (f.axis !== "x") return [f.window.low - more, f.window.high + more];
  const { n } = f.dicke[0];
  let [first, last] = [n - 1, 0];
  for (const { re } of f.dicke) for (let k = 0; k < n; k++) if (re[k * (n + 1)] > 1e-5) [first, last] = [min(first, k), max(last, k)];
  first = max(0, 5 * Math.floor(first / 5));
  last = min(n - 1, 5 * Math.ceil(last / 5));
  return [(n - 1) / 2 - last - 0.5, (n - 1) / 2 - first + 0.5];
}
/** ρ in Dicke states: brightness for the size of ⟨m|ρ|m′⟩ against the largest, hue for its phase. */
function matrix(c, { theme, keep }, f, i, [x, y], r, size) {
  const side = 1.62 * r;
  const at = [x - side / 2 + size * 0.9, y - side / 2 - size * 0.5, side, side];
  const rho = f.dicke[i];
  const [low, high] = splits(f);
  const cols = round(high - low);
  const own = keep[`matrix ${i}`]?.rho === rho ? keep[`matrix ${i}`] : (keep[`matrix ${i}`] = { rho, pixels: {} });
  const j = (rho.n - 1) / 2;
  const grain = max(1, Math.floor(160 / cols));
  const reach = max(1, min(round((2.5 * cols) / side), 3)); // splits either way that make a dot large enough to see
  pixels(c, { width: cols * grain, height: cols * grain, at, keep: own.pixels, key: `${theme.name} ${low} ${high} ${reach}`, fill: (out) => {
    let top = 1e-12;
    for (let k = 0; k < rho.n; k++) top = max(top, rho.re[k * (rho.n + 1)]);
    const read = (a, b) => {
      const [m, k] = [round(j - (high - 0.5 - a)), round(j - (low + 0.5 + b))];
      return m >= 0 && k >= 0 && m < rho.n && k < rho.n ? [rho.re[m * rho.n + k], rho.im[m * rho.n + k]] : [0, 0];
    };
    let strong = 0;
    for (let i = 0; i < rho.re.length; i++) if (Math.hypot(rho.re[i], rho.im[i]) > 0.05 * top) strong++;
    const fat = cols > 40 && strong < 3 * cols ? reach : 0; // single dots and thin lines would be lost among a hundred others
    const seen = (a, b) => {
      let best = read(a, b);
      for (let u = -fat; u <= fat; u++) for (let v = -fat; v <= fat; v++) {
        const other = read(a + u, b + v);
        if (Math.hypot(...other) > Math.hypot(...best)) best = other;
      }
      return best;
    };
    for (let a = 0; a < cols; a++) for (let b = 0; b < cols; b++) {
      const [re, im] = seen(a, b);
      const w = min((Math.hypot(re, im) / top) ** 0.7, 1);
      const hue = phaseColour(re, im);
      const rgb = [0, 1, 2].map((s) => encode(theme.ground[s] * (1 - w) + hue[s] * (theme.light ? 0.75 : 1.15) * w));
      for (let u = 0; u < grain; u++) for (let v = 0; v < grain; v++) {
        const q = 4 * ((a * grain + u) * cols * grain + b * grain + v);
        [out[q], out[q + 1], out[q + 2], out[q + 3]] = [...rgb, 255];
      }
    }
  } });
  const t = marks(low, high, side < 120 ? 2 : 4, j);
  box(c, theme, at, { size: size * 0.88, bottom: { from: low, to: high, ticks: t, name: side > 120 ? "m'" : null }, left: { from: low, to: high, ticks: t, name: side > 120 ? "m" : null } });
}
/** Where the spin points on average, inside the ball, and the way that it came. */
function spin(c, theme, it, v, from = null) {
  const end = it.put(v);
  if (from) {
    const start = it.put(from);
    polyline(c, [start, end], theme.paper, 4.5);
    polyline(c, [start, end], theme.strong, 2);
    disc(c, ...start, 3, theme.paper, theme.strong, 1.4);
  }
  disc(c, ...end, 4.2, theme.strong, theme.paper, 1.5);
}
function lightMap(c, { theme, keep }, map, points, own, reach, [x, y, side], size, bare) {
  const table = shades(theme);
  const from = Array.from({ length: points }, (_, i) => round(((2 * i) / (points - 1) - 1) * (reach / own) * ((points - 1) / 2) + (points - 1) / 2)); // which of the map's own stands there
  pixels(c, { width: points, height: points, at: [x, y, side, side], keep, key: `${theme.name} ${reach}`, fill: (out) => {
    for (let i = 0; i < points; i++) {
      for (let j = 0; j < points; j++) {
        const [b, a] = [from[points - 1 - i], from[j]];
        const value = a < 0 || b < 0 || a >= points || b >= points ? 0 : map[b * points + a];
        const at = (round(min(max(value * PI, -1), 1) * SHADES) + SHADES) * 3;
        const q = 4 * (i * points + j);
        out[q] = table[at];
        out[q + 1] = table[at + 1];
        out[q + 2] = table[at + 2];
        out[q + 3] = 255;
      }
    }
  } });
  axesOf(c, theme, [x, y, side], reach, size, bare);
}
function axesOf(c, theme, [x, y, side], reach, size, bare) {
  polyline(c, [[x, y + side / 2], [x + side, y + side / 2]], theme.veil(0.22), 1);
  polyline(c, [[x + side / 2, y], [x + side / 2, y + side]], theme.veil(0.22), 1);
  const t = ticks(-reach, reach, side < 110 ? 2 : 4);
  box(c, theme, [x, y, side, side], { size, bottom: { from: -reach, to: reach, ticks: t }, left: { from: -reach, to: reach, ticks: t, bare } });
  math(c, "x", x + side - size * 0.9, y + side / 2 - size * 0.35, size, theme.ink, 0.5);
  math(c, "y", x + side / 2 + size * 0.4, y + size * 0.95, size, theme.ink);
}
/** Which colour is which. */
function signs(c, theme, x, y, size, dicke = false) {
  if (dicke) { // hue is the phase, once round
    const [bar, words] = [6 * size, wide("phase of", size)];
    const from = x - (bar + size + words) / 2;
    const end = math(c, "phase of", from, y, size, theme.ink) + size;
    for (let i = 0; i < 48; i++) {
      const a = ((i + 0.5) / 48 - 0.5) * 2 * PI;
      c.fillStyle = css(phaseColour(Math.cos(a), Math.sin(a)), theme.light ? 0.75 : 1.15);
      c.fillRect(end + (bar * i) / 48, y - size * 0.72, bar / 48 + 0.6, size * 0.85);
    }
    return;
  }
  const long = wide("+W", size) + wide("-W", size) + 5 * size;
  let at = x - long / 2;
  for (const [k, what] of [[0, "+W"], [1, "-W"]]) {
    c.fillStyle = signCss(theme, k);
    c.fillRect(at, y - size * 0.72, size * 0.85, size * 0.85);
    at = math(c, what, at + size * 1.25, y, size, theme.ink) + 1.6 * size;
  }
}
const number = (v, digits = 2) => {
  const s = abs(v).toFixed(digits);
  return `${Number(s) && v < 0 ? "-" : ""}${s}`;
};
function key(c, theme, list, x, y, size, most = Infinity) {
  let at = x;
  for (const [what, colour, dash = [], width = 2.2] of list) {
    if (at + 1.7 * size + wide(what, size) > most) return;
    polyline(c, [[at, y - size * 0.3], [at + 1.4 * size, y - size * 0.3]], colour, width, dash);
    at = math(c, what, at + 1.75 * size, y, size, theme.ink) + 0.9 * size;
  }
}
/** Dashed lines where an axis is zero, for as much of a box as is there. */
function zero(c, theme, [x, y, w, h], { bottom, left }) {
  const [a, b] = [bottom, left].map((one) => (one && one[0] < 0 && one[1] > 0 ? -one[0] / (one[1] - one[0]) : null));
  const colour = theme.veil(0.45);
  if (a !== null) polyline(c, [[x + a * w, y], [x + a * w, y + h]], colour, 1, [4, 4]);
  if (b !== null) polyline(c, [[x, y + (1 - b) * h], [x + w, y + (1 - b) * h]], colour, 1, [4, 4]);
}
/** The limits of each axis: as far as there is something to show, or what a hand has set. */
function limits(f, p) {
  if (p.axes !== "fixed") return f;
  const [low, high] = [min(p.jLow, p.jHigh), max(p.jLow, p.jHigh, min(p.jLow, p.jHigh) + 1)];
  const counts = f.mode === "pulses" && f.used.detector === "count";
  const own = { low: low - 0.5, high: high + 0.5, from: counts ? -0.5 : -p.yReach, to: counts ? round(p.yReach) + 0.5 : p.yReach, near: [low, high] };
  return { ...f, window: own, course: [low, high], fixed: { y: p.yReach, current: p.currentReach, chance: p.chanceTop } };
}
/**
 * The window of the map of readings once a hand has moved it: the limits, how far they have moved, and how far they can. The middle stays where there can be atoms and readings,
 * so that it is never lost. Photons are counted in whole steps.
 */
function moved({ chances: [law], outcomes, mode, used }, { low, high, from, to }, { moveJ, moveY }) {
  const j = (law.length - 1) / 2;
  const [x, y] = [(low + high) / 2, (from + to) / 2];
  const ends = { x: [-j - x, j - x], y: [outcomes[0] - y, outcomes.at(-1) - y] };
  const within = (v, [a, b]) => min(max(v, min(a, 0)), max(b, 0));
  const whole = mode === "pulses" && used.detector === "count";
  if (whole) ends.y = ends.y.map(Math.trunc);
  const by = { x: within(moveJ, ends.x), y: within(whole ? round(moveY) : moveY, ends.y) };
  return { low: low + by.x, high: high + by.x, from: from + by.y, to: to + by.y, by, ends, off: Boolean(by.x || by.y) };
}
/** The whole columns, one for each m, that a stretch of the axis lies in. */
function columnsOf(low, high, j) {
  const off = j + 0.5;
  return [Math.floor(low - off + 1e-9) + off, Math.ceil(high - off - 1e-9) + off];
}
/** What a hand can take hold of to move the map: the parts of the picture, which way each goes, and how much of an axis one point is. */
const held = (keep, { by, ends }, [x, y], parts) => (keep.graph = { by, ends, scale: { x, y }, parts });
const partAt = (graph, x, y) => graph?.parts.find(({ at: [a, b, w, h] }) => x >= a && x <= a + w && y >= b && y <= b + h);
const PRESS = 3; // points that a mouse may wander before it moves anything
/** A drag on the map of readings, or on one of its shadows, moves what it shows. Anywhere else the drag turns the balls. */
export const drag = gentle({
  down({ x, y }, { keep }) {
    const part = partAt(keep.graph, x, y);
    if (!part) return false;
    keep.drag = { ...keep.graph, part, from: [x, y], going: false };
    return true;
  },
  move({ x, y }, { keep }, view) {
    const { drag: it } = keep;
    if (!it) return false;
    const [dx, dy] = [x - it.from[0], y - it.from[1]];
    it.going ||= Math.hypot(dx, dy) > PRESS;
    if (!it.going) return true;
    const to = (k, by) => round(100 * min(max(it.by[k] + by * it.scale[k], min(it.ends[k][0], 0)), max(it.ends[k][1], 0))) / 100;
    view.set({ ...(it.part.x && { moveJ: to("x", -dx) }), ...(it.part.y && { moveY: to("y", dy) }) });
    return true;
  },
  up(_, { keep }) {
    keep.drag = null;
    return true;
  },
  cancel(_, { keep }) {
    keep.drag = null;
    return true;
  },
}, { takes: ({ x, y }, { keep }) => Boolean(partAt(keep.graph, x, y)) });

/** Draws in a box only. */
function inside(c, [x, y, w, h], draw) {
  c.save();
  c.beginPath();
  c.rect(x, y, w, h);
  c.clip();
  draw();
  c.restore();
}

// --- where everything goes ----------------------------------------------------------------------------------------------------------------
export function draw(c, state) {
  const { w, h, room = 0, head = 0, params } = state;
  const f = limits(state.frame, params);
  state.keep.graph = null;
  const top = head ? head + 6 : 8;
  const area = [0, top, w, h - top - (room ? room + 6 : 6)];
  const broad = w > 1.12 * area[3];
  const size = broad ? min(max(area[3] / 40, 12), 16) : min(max(w / 34, 11), 15);
  const [x, y, , H] = area;
  const left = broad ? round(w * 0.6) : w;
  const up = broad ? H : H * (f.mode === "pulses" ? 0.565 : 0.6);
  const charts = broad ? [left + 6, y, w - left - 12, H] : [4, y + up + 4, w - 8, H - up - 4];
  const { half } = state.keep; // a guide on a phone shows one half at a time
  if (half && f.mode === "pulses") {
    const small = min(max(w / 34, 11), 15);
    const all = { ...state, frame: f, params: { ...params, ...f.used, axes: params.axes }, size: small, broad: false };
    return half === "balls" ? pulses(c, all, [x + 6, y, w - 12, H], null) : pulses(c, all, null, [4, y, w - 8, H]);
  }
  (f.mode === "pulses" ? pulses : current)(c, { ...state, frame: f, params: { ...params, ...f.used, axes: params.axes }, size, broad }, [x + 6, y, left - 12, up], charts);
}

// --- one pulse ----------------------------------------------------------------------------------------------------------------------------
const names = ({ detector, angle }) => (detector === "count" ? { value: "n", law: "p(n)", ket: "|n>" } : abs(angle - 90) < 1e-9 ? { value: "y", law: "p(y)", ket: "|y>" } : { value: "q", law: "p(q)", ket: "|q>" });
function pulses(c, state, columns_, charts) {
  const places = state.keep.places = {}; // for a guide that points at them
  if (columns_) Object.assign(places, three(c, state, columns_));
  if (!charts) return;
  const [a, b, cw, ch] = charts;
  const lead = 0.9 * state.size; // between the shadow of the map and the numbers of the chart beside it
  const [map, chart] = state.broad ? [[a, b, cw, ch * 0.6], [a, b + ch * 0.6 + 4, cw, ch * 0.4 - 4]] : [[a, b, cw * 0.56, ch], [a + cw * 0.56 + lead, b, cw * 0.44 - lead, ch]];
  joint(c, state, map);
  lower(c, state, chart);
  const about = ([l, t, w_, h_], left = 2) => [l - left, t - 2, w_ + 6 + left, h_ + 10];
  Object.assign(places, { map: about(map), chart: about(chart, 9) });
}
/** The atoms and the light, before, entangled and measured. */
function three(c, state, [x, y, w, h]) {
  const { frame: f, params: p, theme, size, broad, keep } = state;
  const each = w / 3;
  const J = f.axis === "x" ? "<Jx>" : "<Jz>";
  const caption = 3.7 * size;
  const under = 2.9 * size; // the numbers under a map, and the key
  const free = h - caption - under - 1.5 * size;
  const least = broad && h > 430 ? 84 : 0;
  const r = min(each / 2 - size * 0.8, (free - least) * 0.27);
  const side = min(each - 3.3 * size, free - least - 2 * r);
  const strip = least ? min(free - 2 * r - side, 250) : 0;
  const left = h - strip;
  const means = [f.before, f.coupled, f.last];
  const shown = [true, true, f.read];
  ["Before", "Entangled", "Measured"].forEach((name, i) => {
    const mid = x + each * (i + 0.5);
    math(c, name, mid, y + size * 1.05, size * 1.18, shown[i] ? theme.ink : theme.rule, 0.5);
    const at = [mid, y + caption + r];
    const box_ = [mid - side / 2 + size * 0.9, y + caption + 2 * r + 1.5 * size, side];
    if (!shown[i]) {
      disc(c, ...at, r, null, theme.line, 1.2);
      if (f.ahead) math(c, "next", mid, at[1] - size * 0.5, size, theme.ink, 0.5);
      math(c, f.ahead ? "unsent" : "none", mid, at[1] + size * (f.ahead ? 1 : 0.3), size, theme.bar, 0.5);
      c.strokeStyle = theme.line;
      c.lineWidth = 1.2;
      c.strokeRect(...box_, side);
      return;
    }
    const m = means[i];
    const digits = max(abs(m.mean), m.spread) >= 9.95 ? 1 : 2;
    const words = [J, " ", "=", " ", number(m.mean, digits), " ", "pm", " ", number(m.spread, digits)];
    if (wide(words, size) < each - 4) math(c, words, mid, y + size * 2.4, size, theme.ink, 0.5);
    else math(c, words.slice(0, 5), mid, y + size * 2.4, size, theme.ink, 0.5);
    if (p.atomsAs === "dicke") matrix(c, state, f, i, at, r, size);
    else spin(c, theme, ball(c, state, f, i, at, r, size, true), f.spins[i], i === 2 ? f.spins[0] : null);
    if (i < 2) lightMap(c, { theme, keep: mapKeep(keep, i, f.maps[i]) }, f.maps[i], f.points, f.reach, f.fixed?.y ?? f.reach, box_, size * 0.88, false);
    else readLight(c, state, box_, size * 0.88);
  });
  signs(c, theme, x + w / 2, y + caption + 2 * r + 1.5 * size + side + 2.45 * size, size * 0.9, p.atomsAs === "dicke");
  if (strip) wells(c, state, [x, y + left + 8, w, strip - 8]);
  const column = (i) => [x + each * i, y - 4, each, caption + 2 * r + side + 3.4 * size + 4];
  return { before: column(0), entangled: column(1), measured: column(2) };
}
const lower = (c, state, where) => ({ course, estimate: circle, widths, tells })[state.params.panel](c, state, where);
function mapKeep(keep, i, map) {
  const own = keep[`map ${i}`];
  return own?.map === map ? own.pixels : (keep[`map ${i}`] = { map, pixels: {} }).pixels;
}
/** The light once it has been read: |y⟩ is a line, sharp in y and anywhere in x. A photon count leaves a ring. */
function readLight(c, { frame: f, params: p, theme }, [x, y, side], size) {
  const { value, ket } = names(p);
  const reach = f.fixed?.y ?? f.reach;
  const mid = [x + side / 2, y + side / 2];
  const by = side / (2 * reach);
  const q = f.last.reading;
  const colour = signCss(theme, 0);
  inside(c, [x, y, side, side], () => {
    if (value === "n") {
      disc(c, ...mid, sqrt(2 * q + 1) * by, null, colour, 3);
      return;
    }
    const a = (p.angle * PI) / 180;
    const [cos, sin] = [Math.cos(a), Math.sin(a)];
    const at = (s) => [mid[0] + (q * cos - s * sin) * by, mid[1] - (q * sin + s * cos) * by];
    polyline(c, [at(-2 * reach), at(2 * reach)], colour, 3);
  });
  axesOf(c, theme, [x, y, side], reach, size, false);
  const words = [ket, " ", " ", value, " ", "=", " ", number(q, value === "n" ? 0 : 2)];
  const long = wide(words, size) < side - 8 ? words : words.slice(3);
  const w = wide(long, size);
  c.fillStyle = theme.sheer(0.8);
  c.fillRect(x + side - w - 9, y + side - 1.75 * size, w + 6, 1.4 * size);
  math(c, long, x + side - 6, y + side - 0.7 * size, size, theme.ink, 1);
}

/** The two wells, filled as high as each split of the atoms goes, with the light on its way through. */
function wells(c, { frame: f, params: p, theme, size }, [x, y, w, h]) {
  const { reading } = inks(theme);
  const n = p.count;
  const base = y + h - 1.7 * size;
  const mid = x + w * 0.5;
  const half = min(w * 0.2, 150);
  const high = base - y - 4;
  const V = (s) => base - high * min(0.62 * (s * s * 1.9 - 1) ** 2, 1.02); // the potential, with its floors at s = ±0.725
  const edge = (s) => mid + s * half;
  const law = f.read ? f.chances[1] : f.chances[0];
  if (f.axis === "z") {
    // Each split has as much ink as it has chance.
    const top = max(...law);
    for (const side of [-1, 1]) {
      const inner = Float64Array.from(law, (_, m) => (side < 0 ? n - m : m) / n); // the share of the atoms in this well
      const rows = 26;
      for (let k = 0; k < rows; k++) {
        const [low, up] = [k / rows, (k + 1) / rows];
        let full = 0;
        let sum = 0;
        for (let m = 0; m <= n; m++) {
          full += law[m] * min(max((inner[m] - low) * rows, 0), 1);
          sum += law[m];
        }
        const share = full / sum;
        if (share < 0.004 || !top) continue;
        const yy = base - 1 - up * high * 0.56;
        // where the wall is at this height
        const level = min(up * 0.56, 0.6);
        const s0 = sqrt((1 - sqrt(level / 0.62)) / 1.9), s1 = sqrt((1 + sqrt(level / 0.62)) / 1.9);
        const [a, b] = side < 0 ? [edge(-s1), edge(-s0)] : [edge(s0), edge(s1)];
        c.fillStyle = css([0.12, 0.42, 0.72], theme.light ? 0.9 : 1);
        const was = c.globalAlpha;
        c.globalAlpha = was * share;
        c.fillRect(a, yy, b - a, (high * 0.56) / rows + 0.6);
        c.globalAlpha = was;
      }
    }
  }
  const line = [];
  for (let i = 0; i <= 80; i++) {
    const s = -1.13 + (2.26 * i) / 80;
    line.push([edge(s), V(s)]);
  }
  polyline(c, line, theme.ink, 1.8);
  const m = f.read ? f.record.at(-1).z : f.pulse ? f.record[f.pulse - 1].z : f.axis === "z" ? f.before.mean : null;
  if (m !== null && f.axis === "z") {
    math(c, ["nL", " ", "=", " ", number(n / 2 + m, 1)], edge(-0.725), base + 1.25 * size, size, theme.ink, 0.5);
    math(c, ["nR", " ", "=", " ", number(n / 2 - m, 1)], edge(0.725), base + 1.25 * size, size, theme.ink, 0.5);
  } else {
    math(c, "L", edge(-0.725), base + 1.25 * size, size, theme.ink, 0.5);
    math(c, "R", edge(0.725), base + 1.25 * size, size, theme.ink, 0.5);
  }
  // The beam, at half height, from the laser to the detector
  const by = base - high * 0.36;
  const [from, to] = [x + 3.6 * size, x + w - 4.6 * size];
  polyline(c, [[from, by], [to, by]], theme.veil(0.25), 1, [3, 4]);
  c.fillStyle = theme.well;
  c.strokeStyle = theme.ink;
  c.lineWidth = 1.5;
  for (const [a, b] of [[x + 0.4 * size, 3.2 * size], [to, 4.2 * size]]) {
    c.fillRect(a, by - size * 0.8, b, size * 1.6);
    c.strokeRect(a, by - size * 0.8, b, size * 1.6);
  }
  math(c, "source", x + 2 * size, by + 2.1 * size, size * 0.92, theme.soft, 0.5);
  math(c, "detector", to + 2.1 * size, by + 2.1 * size, size * 0.92, theme.soft, 0.5);
  if (f.read) math(c, number(f.last.reading, names(p).value === "n" ? 0 : 2), to + 2.1 * size, by + size * 0.35, size, reading, 0.5);
  if (f.sent && !f.read) { // a wave packet
    const at = from + (to - from) * min(f.share / 0.48, 1);
    const wave = [];
    for (let i = -36; i <= 36; i++) wave.push([at + i, by - Math.cos(i * 0.72) * Math.exp((-i * i) / 260) * size * 0.95]);
    polyline(c, wave.filter(([a]) => a > from && a < to), reading, 2);
  }
}

/** Chances as brightness, in a column for each m. Where there are few, a gap between them says that Jz comes in whole steps. */
function columns(out, theme, cols, points, [gx, gy], value) {
  const ink = [0.13, 0.55, 0.85];
  const reach = cols * gx;
  for (let i = 0; i < points; i++) {
    for (let k = 0; k < cols; k++) {
      const v = value(k, i);
      const rgb = [0, 1, 2].map((s) => encode(theme.ground[s] * (1 - v) + (theme.light ? ink[s] * 0.55 : ink[s] + 0.35 * v * v) * v));
      const none = [0, 1, 2].map((s) => encode(theme.ground[s]));
      for (let a = 0; a < gy; a++) {
        for (let b = 0; b < gx; b++) {
          const q = 4 * ((i * gy + a) * reach + k * gx + b);
          const edge = (gx > 1 && (b === 0 || b === gx - 1)) || (gy > 1 && (a < 2 || a > gy - 3));
          for (let s = 0; s < 3; s++) out[q + s] = edge ? none[s] : rgb[s];
          out[q + 3] = 255;
        }
      }
    }
  }
}

/** P(m, q) as a map, with its two shadows: what the detector reads, and where the atoms are. A reading cuts it along a line. */
function joint(c, state, [x, y, w, h]) {
  const { frame: f, params: p, theme, size, keep } = state;
  const { state: blue, reading } = inks(theme);
  const { value, law } = names(p);
  const small = w < 260;
  const [l, r, t, b] = small ? [3.1 * size, 2.6 * size, (keep.half ? 6 : 3.1) * size, 2.7 * size] : [3.6 * size, 5.4 * size, h * 0.25 + size, 2.8 * size];
  const main = [x + l, y + t, w - l - r, h - t - b];
  const at_ = moved(f, f.window, p);
  const { low, high, from, to, off } = at_;
  const X = (m) => main[0] + (main[2] * (m - low)) / (high - low);
  const Y = (q) => main[1] + main[3] * (1 - (q - from) / (to - from));
  const only = off ? (draw) => inside(c, main, draw) : (draw) => draw();
  const long = f.outcomes.length;
  const j = p.count / 2;
  // the map: a column for each m
  const [first, end] = off ? columnsOf(low, high, j) : [low, high];
  const cols = round(end - first);
  const points = value === "n" ? round(to - from) : min(180, round((to - from) / f.step));
  const grain = [cols < 45 ? 10 : 1, value === "n" ? 10 : 1];
  const fat = cols > 40 && f.chances[0].reduce((n, v) => n + (v > 1e-3), 0) < 6 ? Math.ceil(cols / 60) : 0; // a split or two among a hundred would be a hairline
  const own = keep.joint?.both === f.both ? keep.joint : (keep.joint = { both: f.both, pixels: {} });
  only(() => pixels(c, { width: cols * grain[0], height: points * grain[1], at: off ? [X(first), main[1], X(end) - X(first), main[3]] : main, keep: own.pixels, key: `${theme.name} ${first} ${end} ${from} ${to}`, fill: (out) => {
    const rows = (upper) => Array.from({ length: points }, (_, i) => {
      const q = upper - ((i + 0.5) * (to - from)) / points;
      return round((q - f.outcomes[0]) / f.step);
    });
    const at = rows(to);
    const value_ = (m, i) => (m < 0 || m > p.count || i < 0 || i >= long ? 0 : f.both[m * long + i]);
    // The brightest is that of the map before it was moved, so that nothing changes its colour on the way
    const [home, all] = [f.window, off ? rows(f.window.to) : at];
    let top = 0;
    for (let k = 0; k < round(home.high - home.low); k++) for (const i of all) top = max(top, value_(round(j - (home.low + 0.5 + k)), i));
    const near = (k, i) => {
      let v = 0;
      for (let d = -fat; d <= fat; d++) v = max(v, value_(round(j - (first + 0.5 + k + d)), at[i]));
      return v;
    };
    columns(out, theme, cols, points, grain, (k, i) => min((near(k, i) / (top || 1)) ** 0.7, 1));
  } }));
  zero(c, theme, main, { bottom: [low, high], left: [from, to] });
  const q = f.last?.reading;
  if (f.line) inside(c, main, () => {
    if (f.curve) polyline(c, f.curve.line.map(([m, v]) => [X(m), Y(v)]), reading, 1.1);
    polyline(c, [low, high].map((m) => [X(m), Y(f.line.mean + f.line.slope * m)]), reading, 1.6, [6, 4]);
  });
  if (f.read) inside(c, [main[0], main[1], main[2] + r - 4, main[3]], () => polyline(c, [[main[0], Y(q)], [main[0] + main[2] + r - 4, Y(q)]], reading, 2.2));
  if (f.read && f.line && f.curve) inside(c, main, () => fitting(f).forEach(({ m, held }) => disc(c, X(m), Y(q), held ? 4.6 : 3, null, held ? reading : theme.bar, held ? 2 : 1)));
  const J = f.axis === "x" ? "Jx" : "Jz";
  box(c, theme, main, { size, bottom: { from: low, to: high, name: J, whole: Number.isInteger(j), ticks: marks(low, high, main[2] / (small ? 40 : 52), j) }, left: { from, to, name: value, whole: value === "n" } });
  // its shadow to the right: the chance of each reading
  const beside = [main[0] + main[2] + 5, main[1], r - 11, main[3]];
  const top = f.fixed?.chance ?? max(...f.density);
  const curve = [];
  for (let i = 0; i < long; i++) {
    const v = f.outcomes[i];
    if (v < from || v > to) continue;
    curve.push([beside[0] + beside[2] * min((0.94 * f.density[i]) / top, 1), Y(v)]);
  }
  if (value === "n") for (const [a, yy] of curve) polyline(c, [[beside[0], yy], [a, yy]], blue, 3);
  else polyline(c, curve, blue, 2.2);
  polyline(c, [[beside[0], main[1]], [beside[0], main[1] + main[3]]], theme.rule, 1);
  if (f.read && q >= from && q <= to) disc(c, beside[0] + beside[2] * min((0.94 * f.density[f.outcome]) / top, 1), Y(q), 3.6, reading);
  math(c, law, beside[0] + beside[2] / 2, main[1] + main[3] + (small ? 2.3 : 1.15) * size, size, theme.ink, 0.5); // on a small map clear of its last number
  // and the one above: how the atoms are split, before the reading and after it
  const over = [main[0], y + (small ? 1.2 : 1.5) * size, main[2], t - (small ? 1.6 : 2) * size];
  const [was, is] = f.chances;
  const bar = main[2] / (high - low);
  const bars = (law_, paint) => {
    const most = f.fixed?.chance ?? max(...law_);
    const few = fat && law_.reduce((n, v) => n + (v > 1e-3), 0) < 6;
    for (let m = 0; m <= p.count; m++) {
      const v = j - m;
      if (v < first || v > end || law_[m] < 1e-4 * most) continue;
      const high_ = over[3] * min((0.94 * law_[m]) / most, 1);
      paint(X(v) - bar * (0.4 + (few ? fat : 0)), over[1] + over[3] - high_, bar * (0.8 + (few ? 2 * fat : 0)), high_);
    }
  };
  (off ? (draw) => inside(c, over, draw) : (draw) => draw())(() => {
    c.fillStyle = theme.rule;
    bars(was, (a, b_, u, v) => c.fillRect(a, b_, u, v));
    if (is) {
      c.fillStyle = blue;
      bars(is, (a, b_, u, v) => c.fillRect(a + u * 0.12, b_, u * 0.76, v));
    }
  });
  if (f.line) { // each reading, by way of the straight line
    const points_ = [];
    for (let i = 0; i < long; i++) {
      const m = (f.outcomes[i] - f.line.mean) / f.line.slope;
      if (m >= low && m <= high) points_.push([X(m), over[1] + over[3] * (1 - min((0.94 * f.density[i]) / top, 1))]);
    }
    if (points_.length > 1) polyline(c, points_, reading, 1.8, [6, 4]);
    const guess = f.read ? (q - f.line.mean) / f.line.slope : NaN;
    if (guess >= low && guess <= high && q >= from && q <= to) {
      polyline(c, [[X(guess), over[1]], [X(guess), Y(q)]], reading, 1.2, [2, 3]);
      disc(c, X(guess), Y(q), 3.6, reading);
    }
  }
  polyline(c, [[over[0], over[1] + over[3]], [over[0] + over[2], over[1] + over[3]]], theme.rule, 1);
  held(keep, at_, [(high - low) / main[2], (to - from) / main[3]], [{ at: main, x: true, y: true }, { at: over, x: true }, { at: beside, y: true }]);
  const law2 = f.axis === "x" ? "P(Jx)" : "P(Jz)";
  if (small) math(c, law2, x + w / 2, y + 0.9 * size, size, theme.ink, 0.5);
  else {
    math(c, law2, main[0] - 0.5 * size, over[1] + over[3] * 0.6, size, theme.ink, 1);
    const at = main[0] + main[2] + 0.5 * size;
    const list = [["before", theme.rule, [], 7], ["after", blue, [], 7], ...(f.line ? [["estimate", reading, [5, 3]]] : []), ...(f.line && f.curve ? [["curve", reading, [], 1.1]] : [])];
    list.forEach((it, i) => key(c, theme, [it], at, over[1] + size * (0.9 + 1.35 * i), size * 0.86, x + w + size));
  }
}
/** Ticks at values that m can have. */
function marks(low, high, most, j) {
  const t = ticks(low, high, most, true);
  const off = Number.isInteger(j) ? 0 : 0.5;
  const on = (v) => v > low + 0.4 && v < high - 0.4;
  const each = [];
  const step = high - low > 60 ? 5 : 1;
  for (let v = Math.ceil(low / step) * step + off; v <= high; v += step) if (on(v)) each.push(v);
  return { step: off ? 0.1 : t.step, major: (off ? each.filter((v, i) => i % max(1, t.step) === 0) : t.major).filter(on), minor: each };
}

/** Two or three boxes over each other that share the axis of pulses. */
function rows(c, { frame: f, theme, size }, [x, y, w, h], count, more = 0) {
  const small = w < 260;
  const l = (small ? 2.9 : 3.6) * size;
  const n = f.record.length;
  const all = n + more; // with room for pulses that have not been sent
  const [r, t, gap, b] = [0.9 * size, 1.55 * size, 0.7 * size, 2.7 * size];
  const high = (h - t - (count - 1) * gap - b) / count;
  const boxes = Array.from({ length: count }, (_, i) => [x + l, y + t + i * (high + gap), w - l - r, high]);
  const X = (i) => x + l + (boxes[0][2] * (i + 0.5)) / max(all, 1); // half a pulse of room at each end, so that the last reading can be seen
  const along = all > 1 ? { from: 0.5, to: all + 0.5, whole: true } : { from: 0.5, to: 1.5, ticks: { step: 1, major: all ? [1] : [], minor: [] } };
  const at = ([, top, , tall], [low, up]) => (v) => top + tall * (1 - (v - low) / (up - low));
  const done = (i, left) => box(c, theme, boxes[i], { size, bottom: { ...along, ...(i < count - 1 ? { bare: true } : { name: "pulse" }) }, left });
  if (all > 1) for (const k of f.changes) if (k) for (const [, top, , tall] of boxes) polyline(c, [[X(k - 0.5), top], [X(k - 0.5), top + tall]], theme.veil(0.35), 1, [1, 3]);
  if (!all) math(c, "waits", x + l + boxes[0][2] / 2, boxes[0][1] + high / 2 + 0.3 * size, size, theme.bar, 0.5);
  return { n, boxes, X, at, done, dot: n > 20 ? 2 : 3.2, edge: x + w };
}
/** Points joined by a line, or alone. */
function dotted(c, points, colour, r, width = 2.2, dash = []) {
  const there = points.filter(([, b]) => Number.isFinite(b));
  if (there.length > 1) polyline(c, there, colour, width, dash);
  if (r) for (const d of there) disc(c, ...d, r, colour);
}
/** Pulse after pulse: what was read, and what is known. */
function course(c, state, where) {
  const { frame: f, theme, size, params: p } = state;
  const { state: blue, reading, kalman } = inks(theme);
  const { value } = names(p);
  const mixed = f.start < 1 - 1e-9;
  const { n, boxes, X, at, done, dot, edge } = rows(c, state, where, mixed ? 3 : 2);
  const { from, to, near: [low, top] } = f.window;
  const P = at(boxes[0], [from, to]);
  const Q = at(boxes[1], [low, top]);
  if (n) zero(c, theme, boxes[0], { left: [from, to] }); // else there are words
  zero(c, theme, boxes[1], { left: [low, top] });
  if (n) {
    // Only readings of the same thing stand on one axis
    const same = f.record.map((v, i) => [X(i), v.counts === f.here.counts && v.angle === f.here.angle && v.axis === f.axis ? P(v.reading) : NaN]);
    inside(c, boxes[0], () => dotted(c, same, reading, n > 20 ? 2.2 : 3.4, 1.2));
    inside(c, boxes[1], () => {
      const on = f.record.map((v, i) => [X(i), v]);
      c.beginPath();
      on.forEach(([a, v], i) => c[i ? "lineTo" : "moveTo"](a, Q(v.mean + v.spread)));
      on.slice().reverse().forEach(([a, v]) => c.lineTo(a, Q(v.mean - v.spread)));
      c.closePath();
      const was = c.globalAlpha;
      c.globalAlpha = 0.28;
      c.fillStyle = blue;
      if (n > 1) c.fill();
      c.globalAlpha = was;
      if (f.fits && n > 1) {
        if (f.moves) for (const [i, v] of f.fits.entries()) disc(c, X(i), Q(v), dot, null, reading, 1.4);
        else dotted(c, f.fits.map((v, i) => [X(i), Q(v)]), reading, 0, 1.8, [6, 4]);
      }
      const line = on.flatMap(([a, v], i) => [...(f.paths[i] && i ? f.paths[i].slice(1).map((m, k, all) => [X(i - 1 + (k + 1) / all.length), Q(m)]) : []), [a, Q(v.mean)]]);
      if (n > 1) polyline(c, line, blue, 2.4);
      for (const [a, v] of on) disc(c, a, Q(v.mean), dot, blue);
      if (n === 1) {
        const [a, v] = on[0];
        polyline(c, [[a, Q(v.mean - v.spread)], [a, Q(v.mean + v.spread)]], blue, 2);
      }
    });
    if (mixed) inside(c, boxes[2], () => dotted(c, f.record.map((v, i) => [X(i), at(boxes[2], [0, 1.04])(v.is.purity)]), kalman, dot));
  }
  done(0, { from, to, name: value, whole: value === "n" });
  done(1, { from: low, to: top, name: f.axis === "x" ? "<Jx>" : "<Jz>", whole: top - low > 3 });
  if (mixed) done(2, { from: 0, to: 1.04, name: "purity" });
  key(c, theme, [["state", blue], ...(f.fits ? [f.moves ? ["alone", reading, [1, 3], 3] : ["fit", reading, [6, 4], 1.8]] : [])], boxes[0][0], where[1] + size, size * 0.9, edge);
}
/**
 * How wide the atoms and the estimates from the light are, pulse after pulse, and how much the two have to do with each other. Rings, and dashed lines across, say what the
 * next pulse has: that follows the settings before it is sent.
 */
function widths(c, state, where) {
  const { frame: f, theme, size, params: p } = state;
  const { state: blue, reading, kalman } = inks(theme);
  const next = f.next?.line && f.next.same ? f.next : null;
  const { n, boxes, X, at, done, dot, edge } = rows(c, state, where, 2, next ? 1 : 0);
  const on = f.record.map((v) => (v.line && v.axis === f.axis ? v : { ...v, width: NaN, noise: NaN, correlation: NaN, error: NaN }));
  const gap = p.gap === "shown";
  const top = f.fixed ? (f.window.near[1] - f.window.near[0]) / 2 : 1.12 * max(...[...on, ...(next ? [next] : [])].flatMap((v) => [v.before.spread, v.width, v.noise, gap ? v.error : NaN].filter(Number.isFinite)), 0.5);
  const Y = at(boxes[0], [0, top]);
  const Z = at(boxes[1], [-0.04, 1.04]);
  const across = ([x, , w], y, colour) => polyline(c, [[x, y], [x + w, y]], colour, 1.2, [2, 4]);
  inside(c, boxes[0], () => {
    if (next) across(boxes[0], Y(next.noise), reading);
    dotted(c, on.map((v, i) => [X(i), Y(v.noise)]), reading, 0, 1.6, [6, 4]);
    if (gap) dotted(c, on.map((v, i) => [X(i), Y(v.error)]), kalman, dot, 1.8);
    dotted(c, on.map((v, i) => [X(i), Y(v.width)]), reading, dot);
    dotted(c, on.map((v, i) => [X(i), Y(v.before.spread)]), blue, dot);
    if (next) for (const [v, colour] of [[next.noise, reading], ...(gap ? [[next.error, kalman]] : []), [next.width, reading], [next.before.spread, blue]]) disc(c, X(n), Y(v), max(dot, 2.6), theme.paper, colour, 1.6);
  });
  inside(c, boxes[1], () => {
    if (next) across(boxes[1], Z(abs(next.correlation)), theme.strong);
    dotted(c, on.map((v, i) => [X(i), Z(abs(v.correlation))]), theme.strong, dot, 1.8);
    if (next) disc(c, X(n), Z(abs(next.correlation)), max(dot, 2.6), theme.paper, theme.strong, 1.6);
  });
  done(0, { from: 0, to: top, name: "width" });
  done(1, { from: -0.04, to: 1.04, name: f.axis === "x" ? "corrx" : "corrz" });
  key(c, theme, [["dJest", reading], [f.axis === "x" ? "dJx" : "dJz", blue], ...(gap ? [[f.axis === "x" ? "errorx" : "errorz", kalman]] : []), ["light alone", reading, [6, 4], 1.6]], boxes[0][0], where[1] + size, size * 0.9, edge);
}
/** How many bits the pulse that comes next will tell on average, for other strengths and for other angles. A dot is where it is set, and a ring is the best. */
function tells(c, { frame: f, params: p, theme, size, keep }, [x, y, w, h]) {
  const { reading } = inks(theme);
  if (p.coupling === "swap" || p.detector !== "quadrature" || !f.next) return math(c, "unfit", x + w / 2, y + h / 2, size, theme.bar, 0.5);
  const push = p.coupling === "push";
  const top = strongest(p);
  const { phase, angle, law } = f.next;
  const name = [p.probe, p.amplitude, p.photons, p.sign, p.squeeze].join();
  const own = keep.tells?.name === name ? keep.tells : (keep.tells = { name, of: new Telling(lightOf(p)) });
  if (own.law !== law || own.push !== push) Object.assign(own, { law, push, best: pickFor(own.of, law, p), at: null });
  if (own.at !== `${phase} ${angle}`) {
    const bits = (one) => own.of.bits(law, { phase, angle, push, ...one });
    const low = min(0.002, top / 20);
    Object.assign(own, {
      at: `${phase} ${angle}`, low, now: bits({}),
      strengths: Array.from({ length: 160 }, (_, i) => low * (top / low) ** (i / 159)).map((v) => [v, bits({ phase: v })]),
      angles: Array.from({ length: 46 }, (_, i) => [4 * i, bits({ angle: (i * PI) / 45 })]),
    });
  }
  const limit = p.probe === "coherent" && !push ? ceiling(p.amplitude) : 0;
  const most = 1.12 * max(limit, own.best?.bits ?? 0, ...own.strengths.map(([, v]) => v), 0.1);
  const l = (w < 260 ? 2.9 : 3.6) * size;
  const [t, gap, b] = [1.55 * size, 3.1 * size, 2.7 * size];
  const high = (h - t - gap - b) / 2;
  const boxes = [0, 1].map((i) => [x + l, y + t + i * (high + gap), w - l - 0.9 * size, high]);
  const Y = (i, v) => boxes[i][1] + high * (1 - v / most);
  const across = [(v) => boxes[0][0] + (boxes[0][2] * Math.log(v / own.low)) / Math.log(top / own.low), (v) => boxes[1][0] + (boxes[1][2] * v) / 180];
  const degrees = (angle * 180) / PI;
  boxes.forEach((one, i) => inside(c, one, () => {
    if (limit) polyline(c, [[one[0], Y(i, limit)], [one[0] + one[2], Y(i, limit)]], theme.veil(0.5), 1.2, [2, 4]);
    polyline(c, (i ? own.angles : own.strengths).map(([v, bits]) => [across[i](v), Y(i, bits)]), reading, 2.2);
    const here = across[i](i ? degrees : phase);
    polyline(c, [[here, one[1]], [here, one[1] + high]], theme.veil(0.4), 1);
    disc(c, here, Y(i, own.now), 4, reading, theme.paper, 1);
    if (own.best?.bits > 0.005) disc(c, across[i](i ? own.best.angle : own.best.phase), Y(i, own.best.bits), 5, null, theme.strong, 1.8);
  }));
  const round_ = [0.003, 0.01, 0.03, 0.1, 0.3, 1].filter((v) => v >= own.low && v <= top);
  const minor = [0.001, 0.01, 0.1, 1].flatMap((v) => [1, 2, 3, 4, 5, 6, 7, 8, 9].map((k) => k * v)).filter((v) => v >= own.low && v <= top);
  const marked = { from: 0, to: 1, ticks: { step: 1, major: round_.map((v) => (across[0](v) - boxes[0][0]) / boxes[0][2]), minor: minor.map((v) => (across[0](v) - boxes[0][0]) / boxes[0][2]), words: (v) => String(round_[round_.map((one) => (across[0](one) - boxes[0][0]) / boxes[0][2]).indexOf(v)]) } };
  box(c, theme, boxes[0], { size, bottom: { ...marked }, left: { from: 0, to: most, name: "bits" } });
  math(c, "phi", boxes[0][0] + boxes[0][2] / 2, boxes[0][1] + high + 2.3 * size, size * 1.08, theme.ink, 0.5);
  box(c, theme, boxes[1], { size, bottom: { from: 0, to: 180, ticks: { step: 45, major: [0, 45, 90, 135, 180], minor: Array.from({ length: 13 }, (_, i) => 15 * i) }, name: "theta" }, left: { from: 0, to: most, name: "bits" } });
  let from = boxes[0][0];
  for (const [what, fill, edge] of [["now", reading, theme.paper], ["most", null, theme.strong]]) {
    disc(c, from + 4, y + size * 0.7, 4, fill, edge, 1.6);
    from = math(c, what, from + 12, y + size, size * 0.9, theme.ink) + 0.9 * size;
  }
  if (limit && from + 4 * size + wide("ceiling", size * 0.9) < x + w) key(c, theme, [["ceiling", theme.veil(0.7), [2, 4], 1.4]], from, y + size, size * 0.9, x + w);
}
/** From the reading to an estimate: where the light has gone for each m, the line of all light with this reading, and which m that fits. */
function circle(c, { frame: f, params: p, theme, size }, [x, y, w, h]) {
  const { state: blue, reading } = inks(theme);
  if (!f.curve) return math(c, "none", x + w / 2, y + h / 2, size, theme.bar, 0.5);
  const { value } = names(p);
  const beside = w > 300;
  const brief = !beside && h - 14.2 * size < 0.7 * (w - 4 * size); // the numbers without the formulas
  const side = beside ? min(w * 0.52, h - 3.4 * size) : min(w - 4 * size, h - (brief ? 9.4 : 14.2) * size);
  const main = [x + 3 * size, y + 0.7 * size, side, side];
  const far = f.fixed?.y ?? Math.ceil(max(...f.curve.middles.map(([a, b]) => Math.hypot(a, b))) + 1.6);
  const X = (v) => main[0] + (side * (v + far)) / (2 * far);
  const Y = (v) => main[1] + (side * (far - v)) / (2 * far);
  const [law] = f.chances;
  const top = max(...law);
  zero(c, theme, main, { bottom: [-far, far], left: [-far, far] });
  inside(c, main, () => {
    const was = c.globalAlpha;
    const by = side / (2 * far);
    f.curve.middles.forEach(([a, b], m) => { // each as wide as the vacuum's noise, and as strong as it has chance
      c.globalAlpha = was * 0.3 * (law[m] / top);
      if (law[m] > 0.01 * top) disc(c, X(a), Y(b), by * Math.SQRT1_2, blue);
    });
    c.globalAlpha = was;
    f.curve.middles.forEach(([a, b], m) => disc(c, X(a), Y(b), law[m] > 0.01 * top ? 2.4 : 1.3, law[m] > 0.01 * top ? blue : theme.bar));
    if (!f.read) return;
    const q = f.last.reading;
    const [cos, sin] = [Math.cos(f.here.angle), Math.sin(f.here.angle)];
    const at = (s) => [X(q * cos - s * sin), Y(q * sin + s * cos)];
    polyline(c, [at(-3 * far), at(3 * far)], reading, 2.2);
  });
  const t = ticks(-far, far, side < 140 ? 2 : 4);
  box(c, theme, main, { size, bottom: { from: -far, to: far, ticks: t, name: "x" }, left: { from: -far, to: far, ticks: t, name: "y" } });
  // and the steps in numbers
  const [a, from] = beside ? [main[0] + side + 1.4 * size, main[1] + 1.2 * size] : [x + 0.6 * size, main[1] + side + 4.2 * size];
  const line = (brief ? 1.7 : 1.95) * size;
  const plain_ = p.probe === "coherent" && p.coupling !== "push" && value === "y" && !f.here.about;
  const say = (k, what, colour = theme.ink) => math(c, what, a, from + k * line, size, colour);
  if (!f.line) return;
  if (f.read) say(0, [value, " ", "=", " ", number(f.last.reading)], reading);
  if (!brief) say(beside ? 1.25 : 1, plain_ ? "Jest=" : "Jest:");
  if (!f.read) return;
  const { guess, noise } = f.here;
  const digits = max(abs(guess), noise) >= 9.95 ? 1 : 2;
  say(brief ? 1 : 2.4, ["Jest", " ", "=", " ", number(guess, digits), " ", "pm", " ", number(noise, digits)]);
  const every = fitting(f).sort((u, v) => v.held - u.held || abs(u.m - guess) - abs(v.m - guess));
  const all = (every[0]?.held ? every.filter(({ held }) => held) : every).map(({ m }) => m);
  if (!all.length) return say(brief ? 2 : 3.5, "nothing fits", theme.soft);
  if (!brief) say(3.5, value === "y" ? "bent y" : "bent");
  say(brief ? 2 : 4.5, ["fits", " ", " ", f.axis === "x" ? "Jx" : "Jz", " ", "=", " ", ...all.slice(0, all.some((v) => abs(v) >= 9.95) ? 2 : 3).flatMap((m, i) => [...(i ? [","] : []), number(m, digits)])]);
}

// --- a current ----------------------------------------------------------------------------------------------------------------------------
function current(c, state, [x, y, w, h], charts) {
  const { frame: f, params: p, theme, size, broad } = state;
  const each = w / 2;
  const caption = 2.5 * size;
  const r = min(each / 2 - 1.1 * size, (h * 0.6 - caption - 2.6 * size) / 2);
  const chart = min(h - caption - 2 * r - 2.6 * size, h * 0.52);
  ["exact", "limit"].forEach((name, i) => {
    const mid = x + each * (i + 0.5);
    math(c, name, mid, y + size * 1.05, size * 1.18, theme.ink, 0.5);
    if (p.atomsAs === "dicke") matrix(c, state, f, i, [mid, y + caption + r + 2], r, size);
    else spin(c, theme, ball(c, state, f, i, [mid, y + caption + r + 2], r, size, true), f.spins[i]);
  });
  signs(c, theme, x + each, y + caption + 2 * r + 1.4 * size, size * 0.9, p.atomsAs === "dicke");
  const low = y + h - chart;
  response(c, state, [x, low, each - 4, chart]);
  populations(c, state, [x + each + 4, low, each - 4, chart]);
  const [a, b, cw, ch] = charts;
  // They share the axis of time, so only the lower one has its numbers. Both boxes come out as high as each other.
  const [over, below] = [(broad ? 3.2 : 1.6) * size + 0.5 * size, 4.3 * size];
  const third = f.pure ? 0 : 0.42; // of the others' height, for the purity
  const high = (ch - over - below - (third ? 0.7 * size : 0)) / (2 + third);
  photocurrent(c, state, [a, b, cw, over + high]);
  estimates(c, state, [a, b + over + high, cw, below + high], Boolean(third));
  if (third) pureness(c, state, [a + 4.1 * size, b + over + 2 * high + 2.3 * size, cw - 5 * size, third * high]);
}
/** One pulse alone: what it reads for each m, against the straight line and the even noise that the limit takes for granted. */
function response(c, { frame: f, params: p, theme, size, keep }, [x, y, w, h]) {
  const { reading } = inks(theme);
  const small = w < 230;
  const main = [x + (small ? 2.6 : 3.5) * size, y + 1.6 * size, w - (small ? 3.3 : 4.4) * size, h - 4.3 * size];
  const home = f.window;
  const { value } = names({ detector: "quadrature", angle: p.angle });
  const J = f.axis === "x" ? "Jx" : "Jz";
  const long = f.outcomes.length;
  const j = p.count / 2;
  const own = keep.response?.law === f.law && keep.response.low === home.low && keep.response.high === home.high ? keep.response : (keep.response = { law: f.law, low: home.low, high: home.high, pixels: {}, reach: reachOf(f, j, long) });
  const reach = f.fixed?.y ?? own.reach;
  const at_ = moved(f, { ...home, from: -reach, to: reach }, p);
  const { low, high, from, to, off } = at_;
  const X = (m) => main[0] + (main[2] * (m - low)) / (high - low);
  const Y = (q) => main[1] + main[3] * (1 - (q - from) / (to - from));
  const step = f.outcomes[1] - f.outcomes[0];
  const [first, end] = off ? columnsOf(low, high, j) : [low, high];
  const cols = round(end - first);
  const points = 120;
  const grain = [cols < 45 ? 10 : 1, 1];
  const fill = (out) => {
    let top = 0;
    const at = (k, i, left = first, upper = to) => {
      const m = round(j - (left + 0.5 + k));
      const s = round((upper - ((i + 0.5) * 2 * reach) / points - f.outcomes[0]) / step);
      return m < 0 || m > p.count || s < 0 || s >= long ? 0 : f.law[m * long + s];
    };
    for (let i = 0; i < points; i++) for (let k = 0; k < round(home.high - home.low); k++) top = max(top, at(k, i, home.low, reach));
    columns(out, theme, cols, points, grain, (k, i) => min((at(k, i) / (top || 1)) ** 0.8, 1));
  };
  const map = (at) => pixels(c, { width: cols * grain[0], height: points, at, keep: own.pixels, key: `${theme.name} ${first} ${end} ${from} ${reach}`, fill });
  if (off) inside(c, main, () => map([X(first), main[1], X(end) - X(first), main[3]]));
  else map(main);
  const mean = sqrt(p.efficiency) * f.weak.mean;
  const slope = 2 * f.u[0] * sqrt(f.variance);
  zero(c, theme, main, { bottom: [low, high], left: [from, to] });
  inside(c, main, () => {
    for (const s of [0, -1, 1]) polyline(c, [low, high].map((m) => [X(m), Y(mean + slope * m + s * sqrt(f.variance))]), reading, s ? 1.2 : 2, s ? [2, 3] : [6, 4]);
  });
  box(c, theme, main, { size, bottom: { from: low, to: high, name: J, ticks: marks(low, high, main[2] / 46, j) }, left: { from, to, name: value } });
  held(keep, at_, [(high - low) / main[2], (to - from) / main[3]], [{ at: main, x: true, y: true }]);
  key(c, theme, [["one", css([0.13, 0.6, 0.9], theme.light ? 0.6 : 1), [], 7], ["line", reading, [6, 4], 2]], main[0], y + size, size * 0.9, x + w);
}
function reachOf(f, j, long) {
  let far = 0;
  const { low, high } = f.window;
  for (let m = 0; m <= 2 * j; m++) {
    if (j - m < low || j - m > high) continue;
    let top = 0;
    for (let i = 0; i < long; i++) top = max(top, f.law[m * long + i]);
    for (let i = 0; i < long; i++) if (f.law[m * long + i] > 0.012 * top) far = max(far, abs(f.outcomes[i]));
  }
  return Math.ceil(far);
}
function populations(c, { frame: f, params: p, theme, size, keep }, [x, y, w, h]) {
  const { state: blue, kalman } = inks(theme);
  const small = w < 230;
  const main = [x + (small ? 2.6 : 3.4) * size, y + 1.6 * size, w - (small ? 3.3 : 4.3) * size, h - 4.3 * size];
  const { low, high } = moved(f, { ...f.window, from: 0, to: 0 }, p);
  const j = p.count / 2;
  const X = (m) => main[0] + (main[2] * (m - low)) / (high - low);
  const bar = main[2] / (high - low);
  const [exact, limit] = f.chances;
  // The box ends at the tallest that there has been since the start, by thirds of a power of two, so that it does not breathe with every step.
  const guess = f.k ? f.lines.kalmanSpread[f.k - 1] : 0;
  const tallest = max(...f.prior, ...exact, ...limit, guess > 1e-9 ? min(1 / (guess * sqrt(2 * PI)), 1) : 0);
  const top = f.fixed?.chance ?? min(2 ** (Math.ceil(Math.log2(tallest * 1.04) * 2) / 2), 1.04);
  const Y = (v) => main[1] + main[3] * (1 - v / top);
  inside(c, main, () => {
    for (let m = 0; m <= p.count; m++) {
      const at = X(j - m);
      c.fillStyle = theme.line;
      c.fillRect(at - bar * 0.42, Y(f.prior[m]), bar * 0.84, main[1] + main[3] - Y(f.prior[m]));
      c.fillStyle = blue;
      c.fillRect(at - bar * 0.3, Y(exact[m]), bar * 0.6, main[1] + main[3] - Y(exact[m]));
    }
    const k = f.k - 1;
    if (k >= 0) {
      const [mean, spread] = [f.lines.kalman[k], f.lines.kalmanSpread[k]];
      if (spread > 1e-9) {
        const curve = Array.from({ length: 161 }, (_, i) => {
          const m = low + ((high - low) * i) / 160;
          return [X(m), Y(Math.exp(-((m - mean) ** 2) / (2 * spread ** 2)) / (spread * sqrt(2 * PI)))];
        });
        polyline(c, curve, kalman, 2);
      }
    }
    zero(c, theme, main, { bottom: [low, high] });
    for (let m = 0; m <= p.count; m++) if (limit[m] > top / 200) disc(c, X(j - m), Y(limit[m]), min(3, bar * 0.35), theme.strong, theme.paper, 1);
  });
  box(c, theme, main, { size, bottom: { from: low, to: high, name: f.axis === "x" ? "Jx" : "Jz", ticks: marks(low, high, main[2] / 46, j) }, left: { from: 0, to: top, name: f.axis === "x" ? "P(Jx)" : "P(Jz)" } });
  keep.graph?.parts.push({ at: main, x: true }); // it has its axis from the map beside it
  const at = main[0];
  key(c, theme, [["state", blue, [], 7]], at, y + size, size * 0.9);
  const next = at + 1.75 * size * 0.9 + wide("state", size * 0.9) + 0.9 * size;
  disc(c, next + 3, y + size * 0.72, 3, theme.strong, theme.paper, 1);
  const end = math(c, "limits", next + 10, y + size, size * 0.9, theme.ink) + 0.9 * size;
  key(c, theme, [["kalman", kalman]], end, y + size, size * 0.9, x + w);
}
const run = (values, k, n, X, Y) => {
  const every = max(1, Math.floor(k / 900));
  const out = [];
  for (let i = 0; i < k; i += every) if (Number.isFinite(values[i])) out.push([X((i + 1) / n), Y(values[i])]);
  return out;
};
/** From the first sample to the last, of the whole run: it fills up from the left. */
const span = (n) => {
  const t = ticks(1 / n, 1, 5);
  const first = String(+(1 / n).toPrecision(n < 100 ? 2 : 1));
  return { from: 1 / n, to: 1, name: "t", ticks: { ...t, major: [...(n < 100 ? [1 / n] : []), ...t.major.filter((v) => v > 1 / n + 0.02)], words: (v) => (v === 1 / n ? first : v.toFixed(1)) } };
};
function photocurrent(c, { frame: f, params: p, theme, size, broad }, [x, y, w, h]) {
  const { reading } = inks(theme);
  const { pulses: n, k, lines } = f;
  const top = (broad ? 3.2 : 1.6) * size;
  const main = [x + 4.1 * size, y + top, w - 5 * size, h - top - 0.5 * size];
  const signal = 2 * abs(f.u[0]) * sqrt(n) * max(abs(f.window.low), abs(f.window.high));
  const reach = f.fixed?.current ?? roomy(0, max(signal + 3.2 * sqrt(n), 1.02 * f.most))[1];
  const X = (t) => main[0] + (main[2] * (t - 1 / n)) / (1 - 1 / n || 1);
  const Y = (v) => main[1] + main[3] * (0.5 - v / (2 * reach));
  zero(c, theme, main, { left: [-reach, reach] });
  changes(c, f, theme, main, X);
  inside(c, main, () => {
    const thin = run(lines.current, k, n, X, Y);
    const was = c.globalAlpha;
    c.globalAlpha = 0.5;
    if (thin.length > 1) polyline(c, thin, theme.soft, 0.9);
    c.globalAlpha = was;
    const thick = run(lines.smooth, k, n, X, Y);
    if (thick.length > 1) polyline(c, thick, reading, 2.6);
    if (n < 60) for (const d of thin) disc(c, ...d, 2.4, theme.soft);
  });
  box(c, theme, main, { size, bottom: { ...span(n), name: null, bare: true }, left: { from: -reach, to: reach, name: "I" } });
  const law = f.axis === "x" ? "dYx" : "dYz";
  if (broad) math(c, law, x + w / 2, y + 1.2 * size, size * 1.1, theme.ink, 0.5);
  else math(c, law, main[0] + main[2], main[1] - 0.6 * size, size * 0.9, theme.ink, 1);
  key(c, theme, [["average", reading, [], 2.6], ["one", theme.soft, [], 1]], main[0], main[1] - 0.6 * size, size * 0.9, x + w);
}
/** Where a hand has changed a setting for the pulses from there on. */
const changes = (c, f, theme, [, y, , h], X) => {
  for (const k of f.changes) if (k > 0) polyline(c, [[X((k + 0.5) / f.pulses), y], [X((k + 0.5) / f.pulses), y + h]], theme.veil(0.35), 1, [1, 3]);
};
/** Tr ρ² over time. */
function pureness(c, { frame: f, theme, size }, main) {
  const { state: blue } = inks(theme);
  const { pulses: n, k, lines } = f;
  const X = (t) => main[0] + (main[2] * (t - 1 / n)) / (1 - 1 / n || 1);
  changes(c, f, theme, main, X);
  inside(c, main, () => {
    const line = run(lines.purity, k, n, X, (v) => main[1] + main[3] * (1 - v / 1.04));
    if (line.length > 1) polyline(c, line, blue, 2.4);
  });
  box(c, theme, main, { size, bottom: span(n), left: { from: 0, to: 1.04, name: "purity" } });
}
function estimates(c, { frame: f, theme, size }, [x, y, w, h], bare = false) {
  const { state: blue, reading, kalman } = inks(theme);
  const { pulses: n, k, lines, course: [low, high] } = f;
  const main = [x + 4.1 * size, y + 1.6 * size, w - 5 * size, h - 4.3 * size];
  const list = [["state", blue, [], 2.8], ["limits", theme.strong, [2, 3], 1.5], [f.moved ? "running" : "fit", reading, [6, 4], 1.8], ["kalman", kalman, [], 1.8]];
  const long = list.reduce((sum, [what]) => sum + 2.65 * 0.9 * size + wide(what, size * 0.9), 0);
  const X = (t) => main[0] + (main[2] * (t - 1 / n)) / (1 - 1 / n || 1);
  const Y = (v) => main[1] + main[3] * (1 - (v - low) / (high - low));
  zero(c, theme, main, { left: [low, high] });
  changes(c, f, theme, main, X);
  inside(c, main, () => {
    if (!k) return;
    const every = max(1, Math.floor(k / 300));
    const [up, down] = [[], []];
    for (let i = 0; i < k; i += every) {
      up.push([X((i + 1) / n), Y(lines.kalman[i] + lines.kalmanSpread[i])]);
      down.push([X((i + 1) / n), Y(lines.kalman[i] - lines.kalmanSpread[i])]);
    }
    c.beginPath();
    [...up, ...down.reverse()].forEach(([a, b], i) => c[i ? "lineTo" : "moveTo"](a, b));
    c.closePath();
    const was = c.globalAlpha;
    c.globalAlpha = 0.2;
    c.fillStyle = kalman;
    c.fill();
    c.globalAlpha = was;
    for (const [name, colour, width, dash] of [["fit", reading, 1.8, [6, 4]], ["kalman", kalman, 1.8, []], ["exact", blue, 2.8, []], ["limit", theme.strong, 1.5, [2, 3]]]) {
      const line = run(lines[name], k, n, X, Y);
      if (line.length > 1) polyline(c, line, colour, width, dash);
      else if (line.length) disc(c, ...line[0], 2.5, colour);
    }
  });
  // What the dashed line is, where there is room for it
  const law = [f.moved ? "running" : "fit", " ", "=integral"];
  const room = wide(law, size);
  if (main[3] > 6.5 * size && main[2] > room + 2 * size) {
    const [a, b] = [main[0] + main[2] - room - 0.9 * size, main[1] + 0.5 * size];
    c.fillStyle = theme.sheer(0.8);
    c.fillRect(a - 0.4 * size, b, room + 0.8 * size, 2.3 * size);
    math(c, law, a, b + 1.45 * size, size, reading);
  }
  box(c, theme, main, { size, bottom: bare ? { ...span(n), name: null, bare } : span(n), left: { from: low, to: high, name: f.axis === "x" ? "<Jx>" : "<Jz>", whole: high - low > 3 } });
  key(c, theme, list, min(main[0], x + w - long), y + size, size * 0.9, x + w);
}
