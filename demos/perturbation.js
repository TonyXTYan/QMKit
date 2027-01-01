// Perturbation theory: a system whose states are known, a small change that is turned up, and what each order of the series in its strength makes of the levels
// and the states, beside the exact ones. The physics is in parts/perturbed.js, and docs/perturbation.md derives it.

import { css, phaseColour } from "./kit/colour.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, disc, percent, pixels, polyline, signed } from "./kit/draw.js";
import { axes, decades, even, legend } from "./kit/axes.js";
import { gentle } from "./kit/gentle.js";
import { canvas } from "./kit/pictures.js";
import { drawSheet, drawStrip, fitting, stripHeight } from "./parts/perturbed-equations.js";
import { MOST, Perturbed, WELLS, cells, levelsOf, strongest } from "./parts/perturbed.js";

const { PI, abs, cos, hypot, max, min, round, sin, sqrt } = Math;
const TITLE = 18;

const UNIT = { box: "E₁", oscillator: "ħω", square: "E₁", two: "of the gap", matrix: "" };
const inUnits = (words, system) => (UNIT[system] ? `${words} ${UNIT[system]}` : words);
/** A strength is an energy where the change has the size 1, and a bare number where the change is a matrix with energies in it. */
const strengthOf = (v, system) => (["two", "matrix"].includes(system) ? short(v) : inUnits(short(v), system));
/** A number with three figures or so, and powers of ten where it is small or large. */
export const short = (v) => {
  const size = abs(v);
  if (size === 0) return "0";
  if (!Number.isFinite(size)) return "too large";
  if (size >= 1e5 || size < 1e-3) {
    const [m, e] = size.toExponential(1).split("e");
    return `${v < 0 ? "−" : ""}${m} × 10${[...String(+e)].map((d) => (d === "-" ? "⁻" : "⁰¹²³⁴⁵⁶⁷⁸⁹"[d])).join("")}`;
  }
  return signed(v, size >= 100 ? 1 : size >= 10 ? 2 : 3);
};
const th = (k) => `${k}${k % 100 > 3 && k % 100 < 21 ? "th" : ["th", "st", "nd", "rd"][k % 10] ?? "th"}`;
const ordinal = (k) => ({ 1: "first", 2: "second", 3: "third", 4: "fourth" }[k] ?? th(k));
/** What a level is called: by its number in its system, or by the two numbers of a square box. */
const named = ({ first, pairs, order }, i) => (pairs?.[i] ? `(${pairs[i].join(", ")})` : order ? String(order[i] + 1) : String(i + first));
const listed = (f) => f.group.map((i) => named(f, i)).join(" and ");

// --- pictures ---------------------------------------------------------------------------------------------------------------------------
/** One hue for each order. The exact answer is the strongest line there is. The notes say that these hues are no phases. */
const hues = (theme, orders) => orders.map((k) => (k === 1 ? theme.apart[0] : k === 2 ? theme.apart[2] : theme.apart[1]));

/** The system and the chart, side by side or one above the other, and the equations under both where they have room and no chart of their own: [x, y, w, h] of each. */
export function layout({ w, h, room = 0, head = 0, params = {} }) {
  const top = head ? head + 10 : 4;
  const all = h - top - (room ? room + 4 : 4);
  const low = params.show === "equations" ? 0 : stripHeight(w, all);
  const free = all - (low && low + 8);
  const strip = low ? [12, top + free + 4, w - 24, low] : null;
  const part = params.show === "equations" && w < 640 ? 0.34 : 0.46; // lines of numbers need the room more than the picture does
  if (w > 1.05 * free) return { left: [8, top, part * w - 16, free], right: [part * w + 4, top, (1 - part) * w - 12, free], strip };
  return { left: [8, top, w - 16, 0.48 * free - 4], right: [8, top + 0.48 * free + 4, w - 16, 0.52 * free - 4], strip };
}
/** The well above, and the change on its own below. */
function wellParts([x, y, w, h]) {
  const low = max(54, 0.24 * h);
  return { well: [x, y + TITLE, w, h - low - 2 * TITLE - 4], change: [x, y + h - low, w, low] };
}
/** Four maps: before, exact, the highest order, and the change. */
function maps([x, y, w, h]) {
  const side = max(20, min((w - 10) / 2, h / 2 - TITLE - 3));
  const [x0, y0] = [x + (w - 2 * side - 10) / 2, y + (h - 2 * side - 2 * TITLE - 6) / 2];
  return [0, 1, 2, 3].map((k) => [x0 + (k % 2) * (side + 10), y0 + TITLE + (k > 1 ? side + TITLE + 6 : 0), side, side]);
}
/** The frame of a chart inside its part. */
const inner = ([x, y, w, h]) => ({ x: x + 42, y: y + 2 * TITLE + 2, w: max(20, w - 50), h: max(20, h - 2 * TITLE - 36) });

/** Words over a picture. A list has the same in fewer words, for where `most` pixels are too few for the first. */
const title = (c, theme, words, x, y, most = Infinity) => {
  c.font = `12px ${SANS}`;
  c.textAlign = "left";
  c.fillStyle = theme.soft;
  c.fillText(fitting(c, [words].flat(), most), x, y);
};
const clipped = (c, [x, y, w, h], what) => {
  c.save();
  c.beginPath();
  c.rect(x, y, w, h);
  c.clip();
  what();
  c.restore();
};
/** A curve with the places taken out where it is far off the picture, so that no line has to go there and back. */
const kept = (points, [, y, , h]) => {
  const runs = [[]];
  for (const p of points) {
    if (Number.isFinite(p[1]) && p[1] > y - 3 * h && p[1] < y + 4 * h) runs.at(-1).push(p);
    else if (runs.at(-1).length) runs.push([]);
  }
  return runs.filter((run) => run.length > 1);
};

function drawWell(c, { frame: f, params, theme, hands }, box) {
  const { well, change } = wellParts(box);
  const [x, y, w, h] = well;
  const xOf = (i) => x + (i / (f.x.length - 1)) * w;
  const full = Array.from(f.x, (_, i) => f.ground[i] + f.strength * f.shape[i]);
  // The level stands where its energy is, with the wave on it, and what there is of the well around it.
  const deep = min(...full, ...f.ground);
  const step = max(f.next, 0.2 * abs(f.energy - deep), 0.3);
  const [low, high] = [min(deep, f.energy) - 0.12 * step, f.energy + 1.15 * step + 0.25 * (f.energy - deep)];
  const yOf = (v) => y + h - ((v - low) / (high - low)) * h;
  const peak = max(...["before", "exact"].map((k) => max(...f.psi[k].map(abs))));
  const tall = min(0.3 * h, 0.8 * abs(yOf(f.energy + step) - yOf(f.energy)) + 10) / peak;
  const curve = (psi) => Array.from(psi, (v, i) => [xOf(i), yOf(f.energy) - tall * v]);
  title(c, theme, params.system === "box" ? ["The box and its wave (dotted: before)", "Box and wave"] : ["The oscillator and its wave (dotted: before)", "The oscillator and its wave", "Well and wave"], x, box[1] + 12, w);
  clipped(c, [x, y, w, h], () => {
    c.fillStyle = theme.well;
    c.beginPath();
    c.moveTo(x, y + h);
    full.forEach((v, i) => c.lineTo(xOf(i), max(yOf(v), y - 20)));
    c.lineTo(x + w, y + h);
    c.closePath();
    c.fill();
    polyline(c, Array.from(f.ground, (v, i) => [xOf(i), yOf(v)]), theme.rule, 1.2, [3, 4]);
    polyline(c, full.map((v, i) => [xOf(i), yOf(v)]), theme.bar, 1.8);
    polyline(c, [[x, yOf(f.energy)], [x + w, yOf(f.energy)]], theme.line, 1);
    polyline(c, curve(f.psi.before), theme.soft, 1.4, [2, 4]);
    polyline(c, curve(f.psi.exact), theme.strong, 3.2);
    const [first, , last] = [theme.apart[0], 0, hues(theme, f.orders).at(-1)];
    polyline(c, curve(f.psi.first), first, 1.8, f.orders.length > 1 ? [6, 4] : []);
    if (f.orders.length > 1) polyline(c, curve(f.psi.last), last, 1.8);
  });
  if (params.system === "box") for (const at of [x, x + w]) polyline(c, [[at, y], [at, y + h]], theme.ink, 3);
  // The change by itself, at its full size.
  const [, cy, , ch] = change;
  title(c, theme, hands ? ["The change: draw your own here", "The change: draw", "The change"] : "The change", x, cy - 5, w);
  c.fillStyle = theme.well;
  c.fillRect(x, cy, w, ch);
  const most = max(1, ...f.shape.map(abs));
  const zero = cy + ch / 2;
  polyline(c, [[x, zero], [x + w, zero]], theme.rule, 1);
  polyline(c, Array.from(f.shape, (v, i) => [xOf(i), zero - (v / most) * (ch / 2 - 4)]), theme.ink, 2);
}

function drawSquare(c, { frame: f, params, theme, keep, hands }, box) {
  const [before, exact, last, change] = maps(box);
  const { side } = f;
  const top = max(...f.psi.before.map(abs), ...f.psi.exact.map(abs));
  const wave = (at, name, words) => {
    title(c, theme, words, at[0], at[1] - 5);
    pixels(c, {
      width: side, height: side, at, keep: (keep[name] ??= {}),
      fill: (out) => {
        for (let j = 0, q = 0; j < side; j++) {
          for (let i = 0; i < side; i++, q += 4) {
            const v = f.psi[name][i * side + side - 1 - j] / top;
            const share = min(abs(v), 1);
            const m = /(\d+) (\d+) (\d+)/.exec(css(phaseColour(v, 0).map((p, k) => theme.ground[k] * (1 - share) + p * theme.look.strength * share)));
            for (let k = 0; k < 3; k++) out[q + k] = m[k + 1];
            out[q + 3] = 255;
          }
        }
      },
    });
    c.strokeStyle = theme.rule;
    c.lineWidth = 1.2;
    c.strokeRect(...at);
  };
  const small = before[2] < 150;
  wave(before, "before", small ? "Before" : "Before the change");
  wave(exact, "exact", "Exact");
  wave(last, "last", `${ordinal(params.order)[0].toUpperCase()}${ordinal(params.order).slice(1)} order`);
  const [x, y, w] = change;
  const { change2, place, placeY, width } = params;
  const hill = change2 === "bump" || change2 === "dip";
  title(c, theme, hill && hands && !small ? "The change: drag it" : "The change", x, y - 5);
  const shape = (u, v) => (hill ? Math.exp(-((u - (1 + place) / 2) ** 2 + (v - (1 + placeY) / 2) ** 2) / (width * width / 2)) * (change2 === "dip" ? -1 : 1) : change2 === "tilt" ? 2 * u - 1 : (2 * u - 1) * (2 * v - 1));
  pixels(c, {
    width: side, height: side, at: change, keep: (keep.change ??= {}),
    fill: (out) => {
      for (let j = 0, q = 0; j < side; j++) {
        for (let i = 0; i < side; i++, q += 4) {
          const v = shape((i + 0.5) / side, 1 - (j + 0.5) / side);
          for (let k = 0; k < 3; k++) out[q + k] = theme.tone(k, 0.35 + 0.35 * v);
          out[q + 3] = 255;
        }
      }
    },
  });
  c.strokeStyle = theme.rule;
  c.lineWidth = 1.2;
  c.strokeRect(...change);
  if (hill) disc(c, x + ((1 + place) / 2) * w, y + ((1 - placeY) / 2) * w, 5, change2 === "dip" ? theme.ink : theme.paper, theme.strong, 1.5);
}

/** The matrix as numbers, and what the state is made of. */
function drawMatrix(c, { frame: f, params, theme }, [x, y, w, h]) {
  const n = f.count;
  title(c, theme, ["The matrix at this strength", "The matrix now"], x, y + 12, w);
  const tall = min(34, (0.45 * h - TITLE) / n);
  const wide = min(74, w / n);
  const [x0, y0] = [x + (w - n * wide) / 2, y + TITLE + 4];
  const top = max(...f.matrix.map(abs), 1e-9);
  c.textAlign = "center";
  c.font = `${min(14, 0.42 * tall + 2)}px ${SANS}`;
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      const v = f.matrix[i * n + j];
      c.fillStyle = theme.veil(0.04 + 0.22 * (abs(v) / top));
      c.fillRect(x0 + j * wide + 1.5, y0 + i * tall + 1.5, wide - 3, tall - 3);
      c.fillStyle = i === j ? theme.strong : theme.ink;
      c.fillText(signed(v, 2) || "0", x0 + (j + 0.5) * wide, y0 + (i + 0.5) * tall + 5);
    }
  }
  const from = y0 + n * tall + 24;
  title(c, theme, ["The state: how much of each old one is in it", "The state, in the old ones", "The state"], x, from, w);
  shareBars(c, f, theme, Array.from({ length: n }, (_, i) => i), [x + 30, from + 10, w - 36, y + h - from - 32], params);
}

/** Bars for the amplitudes of the old states: the exact ones behind, and the first and the highest order in front. */
function shareBars(c, f, theme, levels, [x, y, w, h], params) {
  const [first, , last] = [f.shares.first, 0, f.shares.last];
  const all = levels.flatMap((i) => [f.shares.exact[i], first[i], last[i]]);
  let [low, high] = [min(0, ...all), max(0, ...all)];
  const least = max(0.12 * (high - low), 1e-6);
  [low, high] = [min(low, -least), max(high, least)];
  const yOf = (v) => y + (h * (high - v)) / (high - low);
  const zero = yOf(0);
  const wide = w / levels.length;
  const bar = min(wide * 0.7, 60);
  c.font = `12px ${SANS}`;
  axes(c, theme, [x, y, w, h], { left: { at: yOf, ticks: even(low, high, 4) } });
  polyline(c, [[x, zero], [x + w, zero]], theme.rule, 1);
  const hue = hues(theme, f.orders);
  levels.forEach((i, k) => {
    const mid = x + (k + 0.5) * wide;
    const at = (v, left, size, colour) => {
      c.fillStyle = colour;
      c.fillRect(mid + left, min(zero, yOf(v)), size, max(abs(yOf(v) - zero), 0.8));
    };
    at(f.shares.exact[i], -bar / 2, bar, theme.bar);
    at(first[i], -bar * 0.36, bar * 0.3, hue[0]);
    if (params.order > 1) at(last[i], bar * 0.06, bar * 0.3, hue.at(-1));
    c.fillStyle = theme.soft;
    c.textAlign = "center";
    if (wide > 16 || k % 2 === 0) c.fillText(named(f, i), mid, y + h + 14);
  });
}

const orderNames = (orders) => orders.map((k) => (k === 1 ? "1st order" : k === 2 ? "2nd" : th(k)));
/** The row that says which line is which. */
const key = (c, theme, f, [x, y, w], y0) => legend(c, theme, [["Exact", theme.strong, 3], ...orderNames(f.orders).map((name, i) => [name, hues(theme, f.orders)[i], 2])], [x, y0 ?? y, w]);

/** The energies that the chart of levels shows: the lines of the level that is followed, and some room to its neighbours. */
function span(f) {
  const own = f.lines.filter(({ own: mine }) => mine).flatMap(({ values }) => Array.from(values));
  const near = f.lines.filter(({ own: mine }) => !mine).map(({ values }) => values[0]);
  const [low, high] = [min(...own), max(...own)];
  const [below, above] = [near.filter((v) => v < low + 1e-9), near.filter((v) => v > high - 1e-9)];
  const room = 0.35 * (high - low) + 0.35 * f.next;
  return [below.length ? max(max(...below) - 0.15 * f.next, low - room) : low - 0.6 * room, above.length ? min(min(...above) + 0.15 * f.next, high + 1.6 * room) : high + room];
}
function drawLevels(c, { frame: f, params, theme }, box) {
  const at = inner(box);
  const [low, high] = span(f);
  const pane = [at.x, at.y, at.w, at.h];
  const xOf = (s) => at.x + (s / f.most) * at.w;
  const yOf = (E) => at.y + (1 - (E - low) / (high - low)) * at.h;
  title(c, theme, "Levels as the change is turned up", box[0], box[1] + 12);
  key(c, theme, f, [at.x, 0, at.w], box[1] + 12 + TITLE);
  const { kind, radius } = f.reach;
  const ends = kind === "never" ? 0 : (radius ?? Infinity);
  if (ends < f.most) {
    c.fillStyle = theme.veil(theme.light ? 0.05 : 0.08);
    c.fillRect(xOf(ends), at.y, at.x + at.w - xOf(ends), at.h);
  }
  axes(c, theme, pane, {
    bottom: { at: xOf, ticks: even(0, f.most), name: `Strength of the change${["two", "matrix"].includes(params.system) ? "" : ` / ${UNIT[params.system]}`}` },
    left: { at: yOf, ticks: even(low, high) },
  });
  clipped(c, pane, () => {
    const curve = (values) => Array.from(values, (v, j) => [xOf((f.most * j) / (values.length - 1)), yOf(v)]);
    for (const { own, values } of f.lines) if (!own) polyline(c, curve(values), theme.bar, 1.2);
    for (const { own, values } of f.lines) if (own) polyline(c, curve(values), theme.strong, 4);
    f.curves.forEach((rows, k) => {
      for (let g = 0; g < f.group.length; g++) for (const run of kept(curve(rows.map((row) => row[g])), pane)) polyline(c, run, hues(theme, f.orders)[k], 2);
    });
    if (ends < f.most) polyline(c, [[xOf(ends), at.y], [xOf(ends), at.y + at.h]], theme.ink, 1.2, [4, 4]);
    polyline(c, [[xOf(f.strength), at.y], [xOf(f.strength), at.y + at.h]], theme.veil(0.5), 1);
    f.now.forEach((E, k) => disc(c, xOf(f.strength), yOf(E), 4, hues(theme, f.orders)[k], theme.paper, 1));
    disc(c, xOf(f.strength), yOf(f.energy), 5, theme.strong, theme.paper, 1.5);
  });
  if (ends < f.most) {
    c.fillStyle = theme.ink;
    const words = kind === "never" ? "the series never settles" : "the series breaks down";
    const left = xOf(ends) + 6 + c.measureText(words).width < at.x + at.w;
    c.textAlign = left ? "left" : "right";
    c.fillText(words, xOf(ends) + (left ? 6 : -6), at.y + at.h - 8);
  }
}

function drawMixing(c, { frame: f, params, theme }, box) {
  const [x, y, w, h] = box;
  const all = Array.from({ length: min(f.count, f.shares.exact.length) }, (_, i) => i);
  const others = f.mixing ? all.filter((i) => i !== f.at) : all;
  title(c, theme, f.mixing ? `Which other states mix into level ${named(f, f.at)}` : "Which old states make up this one", x, y + 12);
  key(c, theme, f, [x + 42, 0, w - 50], y + 12 + TITLE);
  const parts = f.mixing;
  const upper = parts ? 0.52 * h : h;
  shareBars(c, f, theme, others, [x + 42, y + 2 * TITLE + 4, w - 50, upper - 2 * TITLE - 28], params);
  if (!parts) return;
  // What each of them adds to the energy in the second order.
  const top = y + upper + 6;
  title(c, theme, "What each adds to the second order of the energy", x, top + 12);
  const pane = [x + 42, top + TITLE + 4, w - 50, y + h - top - TITLE - 40];
  const values = others.map((i) => (parts.parts[i - (i > f.at)] ?? 0) * f.strength ** 2);
  const [low, high] = [min(0, ...values), max(0, ...values)];
  const size = max(high - low, 1e-9);
  const yOf = (v) => pane[1] + pane[3] * (0.06 + (0.88 * (high - v)) / size);
  axes(c, theme, pane, { left: { at: yOf, ticks: size < 2e-9 ? [[0, "0"]] : even(low, high, 3) } });
  polyline(c, [[pane[0], yOf(0)], [pane[0] + pane[2], yOf(0)]], theme.rule, 1);
  const wide = pane[2] / values.length;
  others.forEach((i, k) => {
    c.fillStyle = theme.apart[2];
    c.fillRect(pane[0] + (k + 0.2) * wide, min(yOf(0), yOf(values[k])), 0.6 * wide, max(abs(yOf(values[k]) - yOf(0)), 0.8));
    c.fillStyle = theme.soft;
    c.textAlign = "center";
    if (wide > 16 || k % 2 === 0) c.fillText(named(f, i), pane[0] + (k + 0.5) * wide, pane[1] + pane[3] + 14);
  });
  c.fillText("The other level", pane[0] + pane[2] / 2, pane[1] + pane[3] + 29);
}

/** The strengths as complex numbers, with the circle inside which the series works, and the error of each order. */
function drawReach(c, { frame: f, params, theme }, box) {
  const [x, y, w, h] = box;
  const upper = 0.52 * h;
  const { kind, radius, angles } = f.reach;
  title(c, theme, "Complex strengths where the series works", x, y + 12);
  const pane = [x, y + TITLE + 4, w, upper - TITLE - 8];
  const middle = [x + w / 2, pane[1] + pane[3] / 2];
  const near = radius ? min(radius, 2.2 * f.most) : f.most;
  const scale = (pane[3] / 2 - 6) / (1.12 * max(near, 0.55 * f.most));
  clipped(c, pane, () => {
    c.fillStyle = theme.well;
    c.fillRect(...pane);
    if (kind === "always") {
      c.fillStyle = theme.veil(0.1);
      c.fillRect(...pane);
    } else if (radius) disc(c, ...middle, radius * scale, theme.veil(0.1), theme.ink, 1.2);
    polyline(c, [[x, middle[1]], [x + w, middle[1]]], theme.rule, 1);
    polyline(c, [[middle[0], pane[1]], [middle[0], pane[1] + pane[3]]], theme.rule, 1);
    polyline(c, [middle, [middle[0] + f.most * scale, middle[1]]], theme.bar, 3);
    for (const a of kind === "never" ? [0] : angles) {
      const [u, v] = kind === "never" ? middle : [middle[0] + radius * scale * cos(a), middle[1] - radius * scale * sin(a)];
      for (const s of [1, -1]) polyline(c, [[u - 5, v - 5 * s], [u + 5, v + 5 * s]], theme.strong, 2.4);
    }
    disc(c, middle[0] + f.strength * scale, middle[1], 5, theme.strong, theme.paper, 1.5);
  });
  c.fillStyle = theme.soft;
  c.textAlign = "right";
  c.fillText("real", x + w - 6, middle[1] - 6);
  c.textAlign = "left";
  c.fillText("imaginary", middle[0] + 6, pane[1] + 13);
  if (kind !== "always") c.fillText(kind === "never" ? "× where it fails: at 0" : f.group.length > 1 ? "× what stops it" : "× two levels meet", x + 6, pane[1] + pane[3] - 7);
  // The error after each order.
  const top = y + upper + 4;
  title(c, theme, "How far each order is off the exact level", x, top + 12);
  const at = [x + 42, top + TITLE + 2, w - 50, y + h - top - TITLE - 34];
  const floor = 1e-14;
  const logs = f.errors.map((v) => Math.log10(max(v, floor)));
  const lowest = Math.floor(min(...logs));
  const highest = max(min(Math.ceil(max(...logs)), lowest + 18, 4), lowest + 2);
  const yOf = (v) => at[1] + at[3] * (1 - (Math.log10(max(v, floor)) - lowest) / (highest - lowest));
  const xOf = (k) => at[0] + ((k + 0.5) / (MOST + 1)) * at[2];
  axes(c, theme, at, { bottom: { at: xOf, ticks: [0, 5, 10, 15, 20, 25, 30].map((k) => [k, String(k)]), name: "Orders added up" }, left: { at: yOf, ticks: decades(lowest, highest) } });
  const best = bestOf(f);
  clipped(c, at, () => {
    polyline(c, Array.from(f.errors, (v, k) => [xOf(k), max(yOf(v), at[1] - 50)]), theme.rule, 1);
    f.errors.forEach((v, k) => {
      const i = f.orders.indexOf(k);
      disc(c, xOf(k), yOf(v), i >= 0 ? 4.5 : 2.6, i >= 0 ? hues(theme, f.orders)[i] : theme.bar);
    });
    if (best < MOST && best > 0) disc(c, xOf(best), yOf(f.errors[best]), 8, null, theme.strong, 1.5);
  });
}
/** The first order that is as near as the series ever gets, to the last digit or two. */
export const bestOf = ({ errors, energy }) => {
  const least = min(...errors);
  return errors.findIndex((v) => v <= least + 3e-13 * max(1, abs(energy)));
};

/** What the equations need to know of how things are called here. */
const written = ({ frame: f, params, theme }) => ({
  name: (i) => named(f, i).replace(/[() ]/g, ""), hues: hues(theme, f.orders), unit: params.system === "two" ? "" : UNIT[params.system], strength: strengthOf(f.strength, params.system),
  titles: f.orders.map((k) => `${ordinal(k)} order`),
});
const drawEquations = (c, state, box) => drawSheet(c, state.theme, state.frame, state.params, written(state), box);

const charts = { levels: drawLevels, equations: drawEquations, mixing: drawMixing, reach: drawReach };
function draw(c, state) {
  const { left, right, strip } = layout(state);
  const { frame, params } = state;
  (WELLS.includes(params.system) && frame.x ? drawWell : frame.side ? drawSquare : frame.matrix ? drawMatrix : () => {})(c, state, left);
  c.font = `12px ${SANS}`;
  charts[params.show](c, state, right);
  if (strip) drawStrip(c, state.theme, frame, params, written(state), strip);
}

// --- a hand -----------------------------------------------------------------------------------------------------------------------------
const within = ([x, y, w, h], p, more = 4) => p.x >= x - more && p.x <= x + w + more && p.y >= y - more && p.y <= y + h + more;
/** What a press is on: the change of a well, to draw, that of a square, to move, or the chart, whose place across is a strength. */
function under(p, state) {
  const { left, right } = layout(state);
  const { params, frame } = state;
  if (frame.x && within(wellParts(left).change, p)) return "draw";
  if (frame.side && ["bump", "dip"].includes(params.change2) && within(maps(left)[3], p)) return "move";
  const at = inner(right);
  if (params.show === "levels" && within([at.x, at.y, at.w, at.h], p, 8)) return "seek";
  return null;
}
const over = ([x, y, w, h], p) => [min(max((p.x - x) / w, 0), 1), min(max((p.y - y) / h, 0), 1)];
const put = {
  draw(p, state, view) {
    const [u, v] = over(wellParts(layout(state).left).change, p);
    const now = [u, min(max(1.08 * (1 - 2 * v), -1), 1)];
    view.act("draw", ...(state.keep.last ?? now), ...now);
    state.keep.last = now;
  },
  move(p, state, view) {
    const [u, v] = over(maps(layout(state).left)[3], p);
    view.set({ place: round(50 * (2 * u - 1)) / 50, placeY: round(50 * (1 - 2 * v)) / 50 });
  },
  seek(p, state, view) {
    const at = inner(layout(state).right);
    view.seek(over([at.x, at.y, at.w, at.h], p)[0]);
  },
};
const done = (_, { keep }, view) => {
  const had = keep.doing;
  if (had === "draw") view.act("settle");
  keep.doing = keep.last = null;
  return Boolean(had);
};
// The bump of a square is held at once: it is what there is to drag. A finger on the change or on the chart may be on its way down the page.
const hand = gentle({
  down(p, state, view) {
    const doing = under(p, state);
    if (!doing) return false;
    state.keep.doing = doing;
    state.keep.last = null;
    if (doing === "draw" && state.params.change !== "drawn") {
      view.act("take");
      view.set({ change: "drawn" });
    }
    put[doing](p, state, view);
    return true;
  },
  move(p, state, view) {
    if (!state.keep.doing) return false;
    put[state.keep.doing](p, state, view);
    return true;
  },
  up: done,
  cancel: done,
}, { takes: (p, state) => ["draw", "seek"].includes(under(p, state)) });

// --- the lab ----------------------------------------------------------------------------------------------------------------------------
const is = (...systems) => ({ system }) => systems.includes(system);
const byHand = ({ system, change }) => WELLS.includes(system) && change === "drawn";
const hilly = (p) => (WELLS.includes(p.system) && ["bump", "dip"].includes(p.change)) || (p.system === "square" && ["bump", "dip"].includes(p.change2));
const entry = (label, value, more) => range(label, [-5, 5, 0.01], value, { text: (v) => signed(v, 2), exact: true, ...more });
const LEVELS = { e1: 0, e2: 1, e3: 1.2, e4: 3 };
const CHANGE = { v11: 0, v12: 0.5, v13: 0.3, v14: 0.2, v22: 0.1, v23: 0.4, v24: 0.3, v33: -0.1, v34: 0.5, v44: 0 };
const PLAIN = { system: "box", change: "tilt", change2: "bump", level: 1, order: 4, far: 1, within: 0, place: -0.3, placeY: 0.2, width: 0.3, stretch: 1, coupling: 0.5, lean: 0 };

export default define({
  name: "perturbation",
  title: "Perturbation theory",
  kind: "utilities",
  line: "Turn up a small change, and see how far each order can be trusted.",
  shape: "desk",
  modes: "show",
  heavy: true,
  thumb: { from: 0, to: 1, seconds: 8, width: 640 },
  groups: [["system", "System"], ["change", "Change"], ["series", "Series"]],
  params: {
    show: choice("Chart", [["levels", "Levels"], ["equations", "Equations"], ["mixing", "Mixing"], ["reach", "Limits"]], "levels", { look: true, group: "series" }),
    system: choice("System", [["box", "Box"], ["oscillator", "Oscillator"], ["square", "Square box"], ["two", "Two levels"], ["matrix", "Your own matrix"]], PLAIN.system, {
      group: "system", brings: (system) => ({ level: system === "square" ? 2 : 1 }),
    }),
    level: range("Level to follow", [1, 8, 1], PLAIN.level, {
      group: "system", whole: true, limits: (p) => [1, levelsOf(p)], text: (v, p) => (p?.system === "oscillator" ? String(v - 1) : String(v)),
    }),
    size: range("Rows of the matrix", [2, 4, 1], 3, { group: "system", whole: true, when: is("matrix") }),
    ...Object.fromEntries(Object.entries(LEVELS).map(([name, v], i) => [name, entry(`Level ${i + 1}`, v, { group: "system", when: (p) => p.system === "matrix" && i < p.size })])),
    stretch: range("Longer one way by", [1, 1.5, 0.01], PLAIN.stretch, { group: "system", when: is("square"), text: (v) => (v === 1 ? "nothing: a square" : `${round(100 * (v - 1))}%`) }),
    change: choice("The change", [["tilt", "Tilt"], ["bump", "Bump"], ["dip", "Dip"], ["quartic", "$x^4$"], ["drawn", "Drawn by hand"]], PLAIN.change, { group: "change", when: ({ system }) => WELLS.includes(system) }),
    change2: choice("The change of the square", [["bump", "Bump"], ["dip", "Dip"], ["tilt", "Tilt"], ["saddle", "Saddle"]], PLAIN.change2, { group: "change", when: is("square") }),
    place: range("Where, across", [-1, 1, 0.02], PLAIN.place, { group: "change", when: hilly, text: (v) => signed(v, 2, "+") || "0" }),
    placeY: range("Where, up", [-1, 1, 0.02], PLAIN.placeY, { group: "change", when: (p) => p.system === "square" && hilly(p), text: (v) => signed(v, 2, "+") || "0" }),
    width: range("How wide", [0.1, 1, 0.02], PLAIN.width, { group: "change", when: hilly, limits: (p) => [p.system === "square" ? 0.2 : 0.1, 1], text: (v) => v.toFixed(2) }),
    coupling: range("Coupling of the two levels", [0, 1, 0.01], PLAIN.coupling, { group: "change", when: is("two"), exact: true, text: (v) => v.toFixed(2) }),
    lean: range("Moves the upper level by", [-1, 1, 0.01], PLAIN.lean, { group: "change", when: is("two"), exact: true, text: (v) => signed(v, 2, "+") || "0" }),
    ...Object.fromEntries(cells(4).map(([i, j]) => [`v${i}${j}`, entry(i === j ? `Change of level ${i}` : `Between ${i} and ${j}`, CHANGE[`v${i}${j}`], { group: "change", when: (p) => p.system === "matrix" && j <= p.size })])),
    order: range("Orders added up", [1, MOST, 1], PLAIN.order, { group: "series", whole: true }),
    far: range("Turn the change up to", [0.1, 3, 0.05], PLAIN.far, { group: "series", limits: (p) => [0.1, p.system === "square" ? 1.5 : 3], text: (v, p) => (p?.system ? strengthOf(strongest({ ...p, far: v }), p.system) : `${v}×`) }),
    within: range("Take together levels as near as", [0, 3, 0.05], PLAIN.within, {
      group: "series", advanced: true, text: (v, p) => (v ? inUnits(v.toFixed(2), p?.system) : "equal ones only"),
      note: "Levels that lie close make the series fail early. Taken together, they are mixed exactly and only the others are left to the series.",
    }),
    states: choice("Known states in the table", [24, 40, 64].map((n) => [n, String(n)]), 40, {
      group: "series", advanced: true, whole: true, when: ({ system }) => WELLS.includes(system), note: "How many states of the system without the change everything is made of, the exact answer too.",
    }),
  },
  presets: {
    "Box, tilted": { ...PLAIN },
    "Second level, tilted": { ...PLAIN, level: 2 },
    "Bump in the box": { ...PLAIN, change: "bump", place: 0, width: 0.2 },
    "Exact in two orders": { ...PLAIN, system: "oscillator", change: "tilt", order: 2 },
    "Never settles: x⁴": { ...PLAIN, system: "oscillator", change: "quartic", order: 8 },
    "Two equal levels": { ...PLAIN, system: "square", level: 2 },
    "Nearly equal levels": { ...PLAIN, system: "square", level: 2, stretch: 1.03, order: 6 },
    "Nearly equal, together": { ...PLAIN, system: "square", level: 2, stretch: 1.03, within: 0.4, order: 6 },
    "Two levels": { ...PLAIN, system: "two", order: 6 },
    "Your own matrix": { ...PLAIN, system: "matrix", size: 3, ...LEVELS, ...CHANGE },
  },
  again: { act: "afresh" },
  buttons: [
    { label: "Undo", act: "undo", when: byHand, off: ({ strokes }) => !strokes },
    { label: "Clear the drawing", act: "clear", when: byHand, off: ({ blank }) => blank },
  ],
  clock: { unit: "of the greatest strength", end: 1, rest: 1.6, step: 0.02, pace: () => 0.1 },
  scrub: { label: "Strength of the change", step: 0.002, text: (t, p) => strengthOf(t * strongest(p), p.system) },
  still: 0.62,
  simulate: (params) => new Perturbed(params),
  readings: (f) => ({
    strength: f.strength, exact: f.energy, first: f.now[0], ...(f.orders.includes(2) ? { second: f.now[f.orders.indexOf(2)] } : {}), last: f.now.at(-1), error: f.errors[f.orders.at(-1)],
    radius: f.reach.radius, best: bestOf(f), overlap: f.overlap,
  }),
  pictures: {
    stage: canvas(draw, {
      hand,
      hint: ({ system }) => (WELLS.includes(system) ? "Draw a change of your own." : null),
      label: "On the left the system with its wave before the change, in the exact answer and in two orders of the series, and the change itself, which a hand can draw. On the right the levels against the strength of the change, with a curve for each order. Under them stand the Hamiltonian, the state and the energy as equations with their numbers. Three other charts show these in full, which states mix in, and where the series fails.",
    }),
  },
  words: [
    STORY,
    "Perturbation theory starts from a system that is solved and corrects it, one power of the change at a time. The white lines are the exact answer. Each coloured one adds up the series to some order.",
    "Draw a change of your own under the well, or drag the bump of the square. Press the chart of levels to pick a strength.",
  ],
  tell: (f, p) => {
    const [first, last] = [f.errors[1], f.errors[f.orders.at(-1)]];
    const { kind, radius } = f.reach;
    const many = f.group.length > 1;
    const best = bestOf(f);
    const unit = (v) => inUnits(short(v), p.system);
    const story = () => {
      if (kind === "never") return `No strength is small enough here. The orders come closer at first, up to the ${best ? th(best) : "first"} at this strength, and then run away. The first few are still good for a weak change.`;
      if (many && f.group.length === f.count) return "Every level is taken together, so nothing is left to the series: the first order is the exact answer.";
      if (kind === "always" && p.system === "oscillator") return "A tilt only moves the oscillator aside and lowers it. Two orders give its energy exactly, at any strength.";
      if (kind === "always") return "Here the series works at any strength.";
      if (many && f.t < 0.02) return `Levels ${listed(f)} are equal, or taken as if they were. The change itself picks which mixtures of them to start from, so they are worked out together.`;
      if (f.strength > radius) return `Past ${strengthOf(radius, p.system)} more orders make it worse. ${many ? "What stops these levels sits that far out," : "The level meets another one there,"} at a strength that is a complex number, and the series cannot see past that.`;
      if (many) return `The change splits levels ${listed(f)}. Taken together they are mixed exactly, and the series only has to deal with the others.`;
      if (f.near < 0.25 * abs(f.e[f.at] || 1) && f.near < 0.5 * f.next + 1e-9 && p.system === "square") return "The next level is very near, so even a weak change mixes the two strongly. Take them together, in the advanced part.";
      return f.strength < 0.02 * f.most ? "Without the change every order is right. Turn it up and see which one leaves the white line first." : `Each order holds on a little longer than the one before. Beyond ${strengthOf(radius, p.system)} none does.`;
    };
    return {
      story: story(),
      figure: [short(last), `is how far ${ordinal(p.order)} order is off the exact level${UNIT[p.system] ? `, in units of ${p.system === "two" ? "the gap" : UNIT[p.system]}` : ""}`],
      rows: [
        ["Strength", strengthOf(f.strength, p.system)],
        [`Level ${named(f, f.at)}, exact`, unit(f.energy)],
        ["First order", `${short(f.now[0])}, off by ${short(first)}`],
        ...(p.order > 1 ? [["Second order", `${short(f.now[1])}, off by ${short(f.errors[2])}`]] : []),
        ...(p.order > 2 ? [[`${ordinal(p.order)[0].toUpperCase()}${ordinal(p.order).slice(1)} order`, `${short(f.now.at(-1))}, off by ${short(last)}`]] : []),
        ["The series works up to", kind === "never" ? "no strength" : kind === "always" ? "any strength" : `${kind === "found" ? "about " : ""}${strengthOf(radius, p.system)}`],
        ["Closest order here", best >= MOST ? `${MOST} or more` : String(best)],
        ...(f.checked === null ? [] : [["The exact level is good to", unit(f.checked)]]),
        [`State of ${ordinal(p.order)} order`, `${percent(f.overlap)} right`],
      ],
    };
  },
  notes: [
    ["What is computed", `The system without the change has known states. Some 40 of them make a table: their energies, and an integral of the change between each two. Everything is worked out in that table: the exact levels by diagonalising it at each strength, and the series by a recursion that gives any order, here up to ${MOST}. Levels that are equal are taken together from the start.`],
    ["How exact is \"exact\"", "To better than a line's width. A second method is run beside it, and the figures show how far the two are apart in the level that is followed, at the greatest strength. For the box and the oscillator it uses a grid and no table, and the two mostly agree to a millionth, or to a ten-thousandth for a change drawn by hand, which has corners. For the square it is a table two and a half times as large, and the difference is mostly some thousandths. It grows for a narrow bump, a high level and a strong change. Two levels and your own matrix have no such error."],
    ["Why it stops", "As a function of a complex strength, a level goes smoothly until it meets another. The nearest such meeting, though it is hardly ever at a real strength, sets how far the series reaches. Levels taken together may meet each other, but none from outside. The way their states are kept at right angles can also stop them, and sooner. For two levels the place is known exactly. For the others it is read off from how fast 40 orders of the series grow, which is an estimate, good to about a thousandth where the pattern is clear."],
    ["The one that never settles", "For $x^4$ on an oscillator a negative strength, however small, turns the well over far out and nothing is bound. A series that worked for small strengths would have to work there too, so it works for none: its terms grow like factorials (Bender and Wu, 1969). It is still useful, if one stops in time."],
    ["What is left out", "$x^3$ on an oscillator and hydrogen in a field: there the change leaves nothing bound, and an exact level to compare with does not exist. Changes that come and go in time, and the golden rule, are another theory and not in here."],
    ["The colours", "The hues of the orders are no phases. In the maps of the square box they are: one hue where the wave is positive and the opposite one where it is negative."],
  ],
});
