// The pictures of diagrams with loops, in the Standard Model lab: one large, the seven with two loops with what each gives, or all of a kind on one wall, small.

import { polyline } from "../kit/draw.js";
import { SEVEN, count, diagrams, digits, seven, turning } from "./loops.js";
import { MOMENT } from "./rates.js";
import { lineIn, vertexIn } from "./diagram-colours.js";
import { along, runners, strand } from "./diagram-picture.js";
import { chain, chart, inside, room, words } from "./standard-model-view.js";

const { PI, abs, atan2, ceil, cos, floor, hypot, max, min, sin, sqrt } = Math;
export const TALL = 0.62; // the height of a diagram that is 1 wide
const LINE = 0.14; // how high the electron line runs in it
const [LEFT, RIGHT] = [0.04, 0.96];

/**
 * Where a diagram's lines run, in a box 1 wide and TALL high, y upwards. The electron goes from left to right, `photons` are bent lines [from, control, to] with whether each is the magnet's,
 * and `rings` are closed electron loops, [x, y, radius, angles of the vertices].
 */
export function laid(diagram) {
  if (!places.has(diagram)) places.set(diagram, settled(diagram));
  return places.get(diagram);
}
const places = new WeakMap();
function settled({ line, rings, at, to }) {
  const X = (i) => LEFT + ((i + 1) / (line + 1)) * (RIGHT - LEFT);
  const n = to.length;
  const ringOf = [];
  rings.forEach((k, r) => {
    for (let i = 0; i < k; i++) ringOf.push(r);
  });
  const of = (i) => (i < line ? null : ringOf[i - line]);
  const first = rings.map((_, r) => line + rings.slice(0, r).reduce((a, b) => a + b, 0));
  // Each closed loop settles between what it is joined to, as high as the stretch of the electron line below it is long.
  const mid = rings.map(() => 0.5);
  const ends = rings.map(() => [1, 0]);
  for (let round = 0; round < 24; round++) {
    rings.forEach((k, r) => {
      const xs = [];
      for (let i = first[r]; i < first[r] + k; i++) {
        const j = to[i];
        if (j < 0) continue;
        const s = of(j);
        if (s === r) continue;
        xs.push(s === null ? X(j) : mid[s]);
        ends[r] = [min(ends[r][0], s === null ? X(j) : ends[s][0]), max(ends[r][1], s === null ? X(j) : ends[s][1])];
      }
      if (xs.length) mid[r] = xs.reduce((a, b) => a + b, 0) / xs.length;
    });
  }
  const high = (from, till) => min(0.52 * abs(till - from) + 0.05, 0.43);
  const at2 = rings.map((k, r) => {
    const R = k > 2 ? 0.075 : 0.05;
    return [mid[r], LINE + max(high(...ends[r]), R + 0.08), R];
  });
  // Two that would lie on each other make room.
  for (let round = 0; round < 12; round++) {
    at2.forEach((p, r) => at2.slice(0, r).forEach((q) => {
      const d = hypot(p[0] - q[0], p[1] - q[1]);
      const lack = p[2] + q[2] + 0.04 - d;
      if (lack <= 0) return;
      const [a, b] = d > 1e-6 ? [(p[0] - q[0]) / d, (p[1] - q[1]) / d] : [1, 0];
      p[0] += (a * lack) / 2;
      q[0] -= (a * lack) / 2;
      p[1] = min(p[1] + (b * lack) / 2, TALL - p[2] - 0.03);
      q[1] = min(q[1] - (b * lack) / 2, TALL - q[2] - 0.03);
    }));
  }
  const spots = Array.from({ length: line }, (_, i) => [X(i), LINE]);
  const round = rings.map((k, r) => {
    const [x, y, R] = at2[r];
    // Turned so that its vertices look at what they are joined to
    let sx = 0;
    let sy = 0;
    for (let i = 0; i < k; i++) {
      const j = to[first[r] + i];
      const s = j < 0 ? null : of(j);
      if (j >= 0 && s === r) continue;
      const [a, b] = j < 0 ? [x, y + 1] : s === null ? [X(j), LINE + 0.4 * (y - LINE)] : at2[s];
      const angle = atan2(b - y, a - x) + (2 * PI * i) / k;
      sx += cos(angle);
      sy += sin(angle);
    }
    const start = hypot(sx, sy) > 1e-9 ? atan2(sy, sx) : 0;
    const angles = Array.from({ length: k }, (_, i) => start - (2 * PI * i) / k);
    for (const a of angles) spots.push([x + R * cos(a), y + R * sin(a)]);
    return [x, y, R, angles];
  });
  const photons = [];
  for (let i = 0; i < n; i++) {
    const [p, j] = [spots[i], to[i]];
    if (j < 0) photons.push({ path: i < line ? [p, [p[0], LINE / 2], [p[0], 0.01]] : [p, [p[0], (p[1] + TALL) / 2], [p[0], TALL - 0.005]], magnet: true });
    else if (j > i) {
      const q = spots[j];
      if (j < line) photons.push({ path: [p, [(p[0] + q[0]) / 2, LINE + 2 * high(p[0], q[0])], q] });
      else if (i < line) photons.push({ path: [p, [p[0] + 0.12 * (q[0] - p[0]), LINE + 0.8 * (q[1] - LINE)], q] });
      else photons.push({ path: [p, of(i) === of(j) ? [round[of(i)][0], round[of(i)][1]] : [(p[0] + q[0]) / 2, (p[1] + q[1]) / 2 + 0.04], q] });
    }
  }
  return { photons, rings: round, spots, at };
}
/** Many small ones at once, as thin lines. `box(i)` says where the i-th goes: [x, y, width], and `colours` those of electrons and of photons. */
function sketch(c, list, from, till, box, colours, width) {
  const [electrons, light] = colours;
  if (electrons !== light) { // one after the other
    for (const only of [0, 1]) strokes(c, list, from, till, box, colours[only], width, [only === 0, only === 1]);
  } else strokes(c, list, from, till, box, light, width, [true, true]);
}
function strokes(c, list, from, till, box, colour, width, [electrons, light]) {
  c.beginPath();
  for (let i = from; i < till; i++) {
    const { photons, rings } = laid(list[i]);
    const [x, y, w] = box(i);
    const X = (v) => x + v * w;
    const Y = (v) => y + (TALL - v) * w;
    if (electrons) {
      c.moveTo(X(LEFT), Y(LINE));
      c.lineTo(X(RIGHT), Y(LINE));
    }
    if (light) for (const { path: [p, q, r] } of photons) {
      c.moveTo(X(p[0]), Y(p[1]));
      c.quadraticCurveTo(X(q[0]), Y(q[1]), X(r[0]), Y(r[1]));
    }
    if (electrons) for (const [a, b, R] of rings) {
      c.moveTo(X(a + R), Y(b));
      c.arc(X(a), Y(b), R * w, 0, 2 * PI);
    }
  }
  c.strokeStyle = colour;
  c.lineWidth = width;
  c.stroke();
}
/** One diagram, with waves for its photons, in the rectangle. `front` from 0 to 1 is how far what runs through it has come. */
export function large(c, diagram, [x, y, w, h], theme, { colour = theme.ink, phase = 0, front = null, names = false } = {}) {
  const long = min(w, h / TALL);
  if (!(long > 6)) return; // no room for it: a canvas takes no circle with a radius below nothing
  const [x0, y0] = [x + (w - long) / 2, y + (h + TALL * long) / 2];
  const at = ([a, b]) => [x0 + a * long, y0 - b * long];
  const it = laid(diagram);
  const size = min(max(long / 420, 0.42), 1);
  const width = 0.9 + 0.9 * size;
  const ways = [];
  const [matter, light, vertex] = [lineIn(theme, colour, "e"), lineIn(theme, colour, "A"), vertexIn(theme, colour, "ffA")];
  const electron = along([at([LEFT, LINE]), at([RIGHT, LINE])]);
  const n = diagram.line + 1;
  electron.arrowAt = (floor(n / 2) + 0.5) / n; // between two vertices
  strand(c, "lepton", electron, matter, { size, width });
  ways.push(electron);
  for (const { path: [p, q, r] } of it.photons) {
    const points = Array.from({ length: 33 }, (_, i) => {
      const u = i / 32;
      return at([0, 1].map((k) => (1 - u) ** 2 * p[k] + 2 * u * (1 - u) * q[k] + u * u * r[k]));
    });
    const way = along(points);
    strand(c, "photon", way, light, { size: 0.8 * size, width, phase });
    ways.push(way);
  }
  for (const [a, b, R, angles] of it.rings) {
    const [cx, cy] = at([a, b]);
    c.beginPath();
    c.arc(cx, cy, R * long, 0, 2 * PI);
    c.strokeStyle = matter;
    c.lineWidth = width;
    c.stroke();
    if (long < 90) continue;
    const m = angles[0] - PI / angles.length; // which way round it goes, on one of its stretches
    const [px, py] = [cx + R * long * cos(m), cy - R * long * sin(m)];
    const [tx, ty] = [sin(m), cos(m)];
    const s = 2.5 + 3 * size;
    c.beginPath();
    c.moveTo(px + s * tx, py + s * ty);
    c.lineTo(px - s * tx - 0.8 * s * ty, py - s * ty + 0.8 * s * tx);
    c.lineTo(px - s * tx + 0.8 * s * ty, py - s * ty - 0.8 * s * tx);
    c.fillStyle = matter;
    c.fill();
  }
  c.fillStyle = vertex;
  for (const spot of it.spots) {
    c.beginPath();
    c.arc(...at(spot), 1 + 1.9 * size, 0, 2 * PI);
    c.fill();
  }
  if (names) {
    const [ax, ay] = at([LEFT, LINE]);
    words(c, "e⁻", ax - 5, ay + 5, theme.soft, { size: 14, align: "right" });
    words(c, "e⁻", at([RIGHT, LINE])[0] + 5, ay + 5, theme.soft, { size: 14 });
    const m = it.photons.find((p) => p.magnet).path[2];
    const [mx, my] = at(m);
    if (m[1] < LINE) words(c, "magnet", mx + 9, my, theme.soft, { size: 12 });
  }
  if (front !== null) runners(c, ways, x0 + front * long, theme);
}

// --- where things stand ---------------------------------------------------------------------------------------------------------
/** Columns, rows and the width of a cell with which `n` cells, each `tall` times as high as wide, fill a rectangle best. */
export function packed(n, w, h, tall = TALL) {
  let best = [1, n, 0];
  for (let cols = 1; cols <= n; cols++) {
    const rows = ceil(n / cols);
    const each = min(w / cols, h / (rows * tall));
    if (each > best[2]) best = [cols, rows, each];
    else if (cols > 3 * best[0] + 3) break;
  }
  return best;
}
export function loopPlaces(state) {
  const [x, y, w, h] = room(state);
  const small = h < 280; // on a slide
  const wide = w > 1.15 * h && (w >= 560 || small);
  const high = small ? 0 : w >= 560 ? 46 : 42;
  const each = (w - 12) / 5;
  const tabs = small ? [] : [0, 1, 2, 3, 4].map((i) => [x + 6 + i * each, y, each - 6, high]);
  const top = y + high + (small ? 0 : 12);
  const left = h - (top - y);
  const { loops } = state.params;
  const lens = loops > 2;
  if (wide) {
    const share = 0.58;
    const side = [x + share * w + 8, top, (1 - share) * w - 16, left];
    const part = lens ? min(0.4 * left, TALL * side[2] + 22) : 0;
    return { tabs, main: [x + 6, top, share * w - 8, left], lens: lens ? [side[0], top, side[2], part] : null, chart: [side[0], top + part, side[2], left - part] };
  }
  const main = (loops === 1 ? 0.4 : loops === 2 ? 0.56 : 0.42) * left;
  const part = lens ? 0.24 * left : 0;
  return { tabs, main: [x + 6, top, w - 12, main], lens: lens ? [x + 6, top + main + 6, w - 12, part] : null, chart: [x + 2, top + main + part + 8, w - 6, left - main - part - 8] };
}
/** What a card has under its diagram: the number and its bar. A card too low for a diagram above them has the diagram alone. */
const UNDER = 46;
const bare = (h) => (h + 4 - UNDER) / TALL <= 24;
/** The seven cards, and behind them what is left of the last row, for the sum. */
export function sevenPlaces([x, y, w, h]) {
  const fitting = (under, ways) => ways.map((cols) => {
    const rows = ceil(7 / cols);
    const [a, b] = [w / cols, h / rows];
    return { cols, a, b, fits: min(a - 14, (b - under) / TALL) };
  }).reduce((p, q) => (q.fits > p.fits ? q : p));
  const said = fitting(UNDER, [2, 3, 4]);
  const best = said.fits > 24 ? said : fitting(10, [2, 3, 4, 8]);
  const { cols, a, b } = best;
  const cells = Array.from({ length: 7 }, (_, i) => [x + (i % cols) * a + 2, y + floor(i / cols) * b + 2, a - 4, b - 4]);
  const [p, q, , high] = cells[6];
  return [...cells, [p + a, q, x + w - p - a - 2, high]];
}
/** The wall of all diagrams that have come up so far. */
function wallOf([x, y, w, h], n) {
  const [cols, rows, each] = packed(n, w, h);
  return { cols, rows, each, x: x + (w - cols * each) / 2, y: y + (h - rows * each * TALL) / 2, place: (i) => [x + (w - cols * each) / 2 + (i % cols) * each, y + (h - rows * each * TALL) / 2 + floor(i / cols) * each * TALL] };
}

function wall(c, state, box) {
  const { frame, params, theme, keep, still, ratio = 1 } = state;
  const list = diagrams(frame.loops);
  const it = wallOf(box, frame.grid);
  const pad = it.each > 40 ? 0.05 * it.each : 0.02 * it.each;
  const spot = (i) => {
    const [a, b] = it.place(i);
    return [a + pad, b + pad * TALL, it.each - 2 * pad];
  };
  const width = max(min(it.each / 45, 1.3), 0.35);
  const paint = (to, from, till) => {
    if (it.each > 90) for (let i = from; i < till; i++) large(to, list[i], [spot(i)[0], spot(i)[1], spot(i)[2], spot(i)[2] * TALL], theme);
    else {
      // The first have only the one electron line, the rest closed loops as well
      const colours = [lineIn(theme, theme.ink, "e"), lineIn(theme, theme.ink, "A")];
      sketch(to, list, from, min(till, frame.open), spot, colours, width);
      if (theme.hue) {
        to.save();
        to.globalAlpha = 0.6;
      }
      sketch(to, list, max(from, frame.open), till, spot, theme.hue ? colours : [theme.soft, theme.soft], width);
      if (theme.hue) to.restore();
    }
  };
  // Many thousands take a moment, so what stands is kept as a picture, and only new ones are added.
  const paper = !still && globalThis.document && frame.up > 200;
  if (!paper) paint(c, 0, frame.up);
  else {
    const name = [frame.loops, frame.grid, ...box.map((v) => v.toFixed(1)), theme.ink, params.colours, ratio].join();
    if (keep.wall?.name !== name || keep.wall.up > frame.up) {
      const canvas = keep.wall?.canvas ?? document.createElement("canvas");
      canvas.width = ceil(box[2] * ratio);
      canvas.height = ceil(box[3] * ratio);
      keep.wall = { name, canvas, up: 0 };
    }
    if (keep.wall.up < frame.up) {
      const d = keep.wall.canvas.getContext("2d");
      d.setTransform(ratio, 0, 0, ratio, -box[0] * ratio, -box[1] * ratio);
      paint(d, keep.wall.up, frame.up);
      keep.wall.up = frame.up;
    }
    c.drawImage(keep.wall.canvas, box[0], box[1], box[2], box[3]);
  }
  if (frame.pick < frame.up) {
    const [a, b] = it.place(frame.pick);
    const [p, q] = [it.each, it.each * TALL];
    const more = max(0, 9 - q) / 2;
    c.strokeStyle = theme.strong;
    c.lineWidth = 1.6;
    c.strokeRect(a - more, b - more, p + 2 * more, q + 2 * more);
  }
}
const spoken = (v) => v.toLocaleString("en-AU");

export function loopsView(c, state) {
  const { frame, theme, t, still } = state;
  const it = loopPlaces(state);
  const phase = still ? 0.2 : 0.7 * t;
  it.tabs.forEach((box, i) => {
    const on = i + 1 === frame.loops;
    c.strokeStyle = on ? theme.strong : theme.line;
    c.lineWidth = on ? 1.8 : 1;
    c.strokeRect(...box);
    const mid = box[0] + box[2] / 2;
    words(c, spoken(frame.counts[i]), mid, box[1] + 19, on ? theme.strong : theme.ink, { size: 16, bold: true, align: "center" });
    words(c, `${i + 1} ${i ? "loops" : "loop"}`, mid, box[1] + 35, theme.soft, { size: 11.5, align: "center" });
  });
  const front = still ? null : (t % 4.2) / 3.4;
  if (frame.loops === 1) large(c, diagrams(1)[0], [it.main[0] + 24, it.main[1], it.main[2] - 48, it.main[3] - 6], theme, { phase, names: true, front: front > 1 ? null : front, colour: theme.ink });
  else if (frame.loops === 2) {
    const most = max(...frame.each.map(abs), 0.5);
    sevenPlaces(it.main).forEach((box, i) => {
      const [x, y, w, h] = box;
      if (i === 7) {
        const tight = bare(h);
        words(c, frame.total, x + w / 2, y + h / 2 + (tight ? 5 : 4), theme.strong, { size: min(tight ? 14 : w > 190 ? 34 : 21, w / 4.2), bold: true, align: "center" });
        if (!tight) words(c, frame.on.every(Boolean) ? "all seven" : "those left in", x + w / 2, y + h / 2 + 24, theme.soft, { size: min(12.5, w / 5), align: "center" });
        return;
      }
      const on = frame.on[i];
      c.strokeStyle = on ? theme.rule : theme.line;
      c.lineWidth = 1;
      c.strokeRect(...box);
      const tight = bare(h);
      large(c, SEVEN[i].diagram, tight ? [x + 3, y + 3, w - 6, h - 6] : [x + 5, y + 5, w - 10, h - UNDER], theme, { phase, colour: on ? theme.ink : theme.rule });
      if (tight) return;
      const mid = x + w / 2;
      words(c, frame.said[i], mid, y + h - 22, on ? theme.strong : theme.rule, { size: min(14, w / 4.2), bold: true, align: "center" });
      // Its share as a bar to the left or right of the middle
      const long = (min(w - 24, 220) / 2) * (frame.each[i] / most);
      polyline(c, [[mid, y + h - 16], [mid, y + h - 6]], theme.rule, 1);
      c.fillStyle = on ? theme.bar : theme.line;
      c.fillRect(min(mid, mid + long), y + h - 14, abs(long), 6);
    });
  } else {
    wall(c, state, it.main);
    const [x, y, w, h] = it.lens;
    const d = diagrams(frame.loops)[frame.pick];
    large(c, d, [x + 4, y, w - 8, h - 22], theme, { phase });
    words(c, `No. ${spoken(frame.pick + 1)} of ${spoken(frame.counts[frame.loops - 1])}`, x + w / 2, y + h - 5, theme.soft, { size: 12.5, align: "center" });
  }
  if (it.chart[3] > 90) (frame.loops === 2 ? gauges : orders)(c, it.chart, state);
}

// --- the charts -----------------------------------------------------------------------------------------------------------------
const GAUGES = [-1, 4];
/** What each of the seven gives in every gauge, and the sum of those left in. */
function gauges(c, box, { frame, params, theme }) {
  const xs = Array.from({ length: 51 }, (_, i) => GAUGES[0] + (i / 50) * (GAUGES[1] - GAUGES[0]));
  const all = xs.map((xi) => seven(xi, params.soft));
  const at = (i) => xs.map((xi, k) => [xi, all[k][i]]);
  const sums = xs.map((xi, k) => [xi, all[k].reduce((s, v, i) => s + (frame.on[i] ? v : 0), 0)]);
  const [low, high] = [-1, 1].map((sign) => sign * max(1, 1.1 * max(...sums.map(([, v]) => sign * v), ...frame.each.map((v, i) => (frame.on[i] ? sign * v : 0)))));
  chart(c, box, theme, {
    x: { from: GAUGES[0], to: GAUGES[1], name: "gauge ξ", ticks: [[-1, "−1"], [0, "Landau 0"], [1, "Feynman 1"], [2, "2"], [3, "Yennie 3"], [4, "4"]].filter(([v]) => box[2] > 330 || v !== 2) }, y: { from: low, to: high, name: "times (α/π)²" },
    curves: [...SEVEN.map((_, i) => ({ points: at(i), colour: frame.on[i] ? theme.bar : theme.line, width: 1.2, name: i ? null : "each alone" })), { points: sums, colour: theme.strong, width: 2.6, name: frame.on.every(Boolean) ? "all seven" : "those left in" }],
    mark: params.gauge, value: frame.sum,
  });
}
/** The number of diagrams with each number of loops, and how much they give together. */
function orders(c, box, { frame, params, theme }) {
  const a = 1 / (params.strength * PI);
  const n = Array.from({ length: 10 }, (_, i) => i + 1);
  const terms = MOMENT.map(([v], i) => [i + 1, abs(v) * a ** (i + 1)]);
  const many = n.map((k) => [k, count(k)]);
  chart(c, box, theme, {
    x: { from: 0.5, to: 10.5, name: "loops", ticks: n.map((k) => [k, String(k)]) }, y: { from: 10 ** min(floor(Math.log10(min(...terms.map(([, v]) => v)))), -3), to: 1e11, log: true, name: "" },
    curves: [{ points: many, colour: theme.strong, width: 2, name: "diagrams" }, { points: terms, colour: theme.bar, width: 2, dash: [5, 4], name: "what they give together" }],
    dots: [...many, ...terms], mark: frame.loops, value: count(frame.loops),
  });
}
/** The small chart: how the seven add up, or how the terms would go on if every diagram counted for one (α/π)ⁿ. */
export function loopsSmall(c, { frame, params, w, h, theme }) {
  if (frame.loops === 2) return chain(c, [6, 6, w - 12, h - 12], { arrows: frame.each.map((v) => [v, 0]), names: SEVEN.map((_, i) => `${i + 1}`), on: frame.on }, theme, { title: false });
  const alpha = 1 / params.strength;
  const turn = turning(alpha);
  const to = max(12, ceil(2.1 * turn));
  const step = max(1, floor(to / 80));
  const points = [];
  for (let n = 1; n <= to; n += step) points.push([n, digits(n) + n * Math.log10(alpha / PI)]);
  const ys = points.map((p) => p[1]);
  const [low, high] = [min(...ys), max(...ys)];
  const X = (n) => 10 + ((n - 1) / (to - 1)) * (w - 20);
  const Y = (v) => 10 + ((high - v) / (high - low || 1)) * (h - 48);
  polyline(c, [[X(turn), 8], [X(turn), h - 30]], theme.soft, 1, [3, 4]);
  polyline(c, points.map(([n, v]) => [X(n), Y(v)]), theme.strong, 2);
  words(c, `${turn}`, X(turn), h - 18, theme.ink, { size: 11, align: turn < 0.1 * to ? "left" : "center" });
  words(c, "size of the terms, loop after loop, if each diagram counted alike", 10, h - 4, theme.soft, { size: 10.5 });
  return undefined;
}

/** A press picks how many loops, leaves one of the seven out, or picks a diagram on the wall. */
export function pressLoops(p, state, view) {
  const it = loopPlaces(state);
  const { frame } = state;
  const tab = it.tabs.findIndex((box) => inside(p, box));
  if (tab >= 0) {
    view.set({ loops: tab + 1 });
    return true;
  }
  if (!inside(p, it.main)) return false;
  if (frame.loops === 2) {
    const i = sevenPlaces(it.main).findIndex((box) => inside(p, box));
    if (i < 0 || i > 6) return false;
    view.set({ diagrams: frame.on.flatMap((v, k) => ((k === i ? !v : v) ? [k + 1] : [])).join("+") || "none" });
    return true;
  }
  if (frame.loops === 1) return false;
  const on = wallOf(it.main, frame.grid);
  const [col, row] = [floor((p.x - on.x) / on.each), floor((p.y - on.y) / (on.each * TALL))];
  const i = row * on.cols + col;
  if (col < 0 || col >= on.cols || i < 0 || i >= frame.up) return false;
  view.act("pick", i);
  return true;
}
/** How many cells the wall is laid out for while its diagrams come up, by twos and threes, so that it zooms out in steps. */
export const gridFor = (up, all) => min(all, ceil(1.55 ** ceil(Math.log(max(up, 1)) / Math.log(1.55))));
export const RISE = (n) => 1.2 + 0.9 * n; // seconds until all are up
export const risen = (n, all, u) => (u >= RISE(n) ? all : max(1, floor(all ** min(sqrt(u / RISE(n)) * 0.5 + (0.5 * u) / RISE(n), 1))));
