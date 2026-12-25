// The pictures of demos/field-tunnelling.js: the diagrams in a row, their amplitudes as arrows, the wave at the wall, and for one loop the wall as the loop sees it.

import { axes, even, legend, round, upTo } from "../kit/axes.js";
import { css, phaseColour } from "../kit/colour.js";
import { SANS, disc, polyline, signed } from "../kit/draw.js";

const { PI, abs, atan2, ceil, cos, floor, hypot, log10, max, min, sin } = Math;

const say = (c, text, x, y, style, { size = 13, align = "left", weight = "" } = {}) => {
  c.font = `${weight} ${size}px ${SANS}`.trim();
  c.textAlign = align;
  c.fillStyle = style;
  c.fillText(text, x, y);
};
const within = (c, [x, y, w, h], draw) => {
  c.save();
  c.beginPath();
  c.rect(x, y, w, h);
  c.clip();
  draw();
  c.restore();
};
/** "0.62", "13" or "2 × 10⁶". */
const UP = ["⁰", "¹", "²", "³", "⁴", "⁵", "⁶", "⁷", "⁸", "⁹"];
export function short(v) {
  if (!(v > 0)) return "0";
  if (v >= 0.0995 && v < 9.95) return v.toFixed(2);
  if (v >= 9.95 && v < 9999.5) return String(Math.round(v));
  const e = floor(log10(v) + 1e-9);
  if (e < 0 && e > -4) return v.toFixed(1 - e);
  return `${(v / 10 ** e).toFixed(0)} × 10${e < 0 ? "⁻" : ""}${[...String(abs(e))].map((d) => UP[d]).join("")}`;
}
export const change = (v) => `${signed(100 * v, abs(v) < 0.0995 ? 2 : 1, "+")}%`;

/** Where things are: the row of diagrams on top, and two more pictures under it, side by side or one above the other. */
export function layoutOf({ w, h, room = 0, head = 0 }) {
  const top = head + 6;
  const low = h - room - 6;
  const small = w < 620;
  const row = low - top < 230 ? 0 : small ? 74 : min(104, 0.2 * (low - top));
  const from = top + row + (row ? 10 : 0);
  const free = low - from;
  const pad = small ? 10 : 18;
  if (w > 1.25 * free) {
    const left = min(free, 0.52 * w - pad);
    return { small, row: [pad, top, w - 2 * pad, row], first: [pad, from, left, free], second: [pad + left + 24, from, w - 2 * pad - left - 24, free] };
  }
  const upper = 0.58 * free;
  return { small, row: [pad, top, w - 2 * pad, row], first: [pad, from, w - 2 * pad, upper], second: [pad, from + upper + 8, w - 2 * pad, free - upper - 8] };
}

// --- diagrams -------------------------------------------------------------------------------------------------------------------------------
/** The wall's part in a diagram: a circle with a cross, on a dashed line that ends at the particle's. */
function meeting(c, x, base, r, up, ink, soft) {
  polyline(c, [[x, base], [x, base - up + r]], soft, 1.3, [3, 3]);
  disc(c, x, base - up, r, null, ink, 1.3);
  const d = r * 0.7;
  polyline(c, [[x - d, base - up - d], [x + d, base - up + d]], ink, 1.2);
  polyline(c, [[x - d, base - up + d], [x + d, base - up - d]], ink, 1.2);
  disc(c, x, base, 2.4, ink);
}
/** One diagram with n meetings, in a box. */
function diagram(c, theme, n, [x, y, w, h], on) {
  const ink = on ? theme.strong : theme.soft;
  const base = y + h * 0.8;
  polyline(c, [[x, base], [x + w, base]], ink, on ? 2 : 1.4);
  const r = 5;
  const room = floor(w / 14);
  const at = n <= room ? Array.from({ length: n }, (_, k) => x + (w * (k + 0.5)) / n) : [9, 24, w - 24, w - 9].map((v) => x + v); // too many for the line: the first and the last two
  for (const u of at) meeting(c, u, base, r, h * 0.52, ink, on ? theme.ink : theme.rule);
  if (n > room) say(c, `… ${n} …`, x + w / 2, base - h * 0.3, ink, { size: 12, align: "center" });
}
/** The sum so far: as many diagrams as there is room for, the newest one bright, each with the size of what it adds. */
function rowOf(c, theme, [x, y, w, h], frame) {
  if (h < 40) return;
  const { n, terms } = frame;
  const sign = 22;
  const cell = w < 600 ? 74 : 104;
  const many = max(2, floor((w + sign - 30) / (cell + sign)));
  const first = max(0, min(n - many + 1, terms.length - many)); // the newest stands at the right once the row is full
  const wide = (w - 26 - (many - 1) * sign) / many;
  for (let i = 0; i < many; i++) {
    const k = first + i;
    if (k >= terms.length) break;
    const at = x + i * (wide + sign);
    c.globalAlpha = k > n ? 0.25 : 1;
    diagram(c, theme, k, [at, y, wide, h - 20], k === n);
    say(c, k > n ? "" : short(hypot(...terms[k])), at + wide / 2, y + h - 4, k === n ? theme.strong : theme.soft, { size: 12, align: "center" });
    c.globalAlpha = 1;
    say(c, i < many - 1 ? "+" : "+ …", at + wide + 6, y + (h - 20) * 0.8 + 5, theme.soft, { size: 15 });
  }
}

// --- arrows ---------------------------------------------------------------------------------------------------------------------------------
export function arrow(c, [x0, y0], [x1, y1], colour, width = 2.4) {
  const long = hypot(x1 - x0, y1 - y0);
  if (long < 0.7) return;
  const turn = atan2(y1 - y0, x1 - x0);
  const tip = min(9, 0.45 * long);
  const [cx, cy] = [x1 - tip * 0.8 * cos(turn), y1 - tip * 0.8 * sin(turn)];
  polyline(c, [[x0, y0], [cx, cy]], colour, width);
  c.beginPath();
  c.moveTo(x1, y1);
  for (const side of [-1, 1]) c.lineTo(x1 - tip * cos(turn + side * 0.42), y1 - tip * sin(turn + side * 0.42));
  c.closePath();
  c.fillStyle = colour;
  c.fill();
}
/** What the picture has to show after n arrows: a middle and half a side. */
function framing(frame, n) {
  const list = [[0, 0], [1, 0], frame.exact.T, ...frame.sums.slice(0, n + 1)];
  const [xs, ys] = [list.map((v) => v[0]), list.map((v) => v[1])];
  const [a, b, d, e] = [min(...xs), max(...xs), min(...ys), max(...ys)];
  return [(a + b) / 2, (d + e) / 2, max(b - a, e - d, 0.8) * 0.62];
}
function plane(c, theme, [x, above, w, tall], state) {
  const { frame, params } = state;
  const { n, share, terms, sums, exact, guess } = frame;
  const [y, h] = [above + 38, tall - 38];
  const side = min(w, h);
  if (side < 60) return;
  const [a, b] = [framing(frame, n), framing(frame, min(n + 1, terms.length - 1))];
  const s = share * share * (3 - 2 * share);
  const mid = params.zoom === "still" ? [0.45, -0.25, 1.15] : [a[0] + (b[0] - a[0]) * s, a[1] + (b[1] - a[1]) * s, a[2] * (b[2] / a[2]) ** s];
  const k = side / 2 / mid[2];
  const at = ([u, v]) => [x + w / 2 + (u - mid[0]) * k, y + h / 2 - (v - mid[1]) * k];
  within(c, [x, y, w, h], () => {
    const [o, one] = [at([0, 0]), at([1, 0])];
    polyline(c, [[x, o[1]], [x + w, o[1]]], theme.line, 1);
    polyline(c, [[o[0], y], [o[0], y + h]], theme.line, 1);
    c.beginPath();
    c.arc(...o, k, 0, 2 * PI);
    c.strokeStyle = theme.rule;
    c.lineWidth = 1;
    c.setLineDash([2, 4]);
    c.stroke();
    c.setLineDash([]);
    if (k > 26) {
      say(c, "0", o[0] - 6, o[1] + 15, theme.soft, { size: 12, align: "right" });
      say(c, "1", one[0] + 6, one[1] + 15, theme.soft, { size: 12 });
    }
    const far = 4 * mid[2] * k; // longer lines than this only cost time
    for (let j = 0; j <= min(n + 1, terms.length - 1); j++) {
      const grown = j <= n ? 1 : s;
      if (!grown) break;
      const from = j ? sums[j - 1] : [0, 0];
      const to = [from[0] + terms[j][0] * grown, from[1] + terms[j][1] * grown];
      if (hypot(...terms[j]) * k > 40 * far) break;
      const colour = css(phaseColour(...terms[j]).map((v) => v * (theme.light ? 0.8 : 1)));
      arrow(c, at(from), at(to), colour, j >= n ? 3 : 2.2);
    }
    const goal = at(exact.T);
    disc(c, ...goal, 8, null, theme.strong, 2);
    if (guess && n >= 2) disc(c, ...at(guess), 4, theme.strong, theme.paper, 1);
  });
  say(c, w < 330 ? "One arrow for each diagram" : "Amplitude to get through: one arrow for each diagram", x, above + 12, theme.soft, { size: 12 });
  disc(c, x + 7, above + 25, 5.5, null, theme.strong, 1.8);
  say(c, "all of them", x + 18, above + 29, theme.ink, { size: 12 });
  disc(c, x + 101, above + 25, 3.5, n >= 2 ? theme.strong : theme.rule);
  say(c, n >= 2 ? `continued from these ${n + 1}` : "continued: takes 3 of them", x + 110, above + 29, n >= 2 ? theme.ink : theme.rule, { size: 12 });
}

// --- the wave at the wall -------------------------------------------------------------------------------------------------------------------
function waves(c, theme, [x, y, w, h], { frame, params }) {
  if (h < 80 || w < 120) return;
  const { profile: { z, now, all, ends, shape }, n } = frame;
  const at = [x + 26, y + 38, w - 34, h - 38 - 32];
  const half = z.at(-1);
  const high = max(ceil(2.3 * max(...all)) / 2, 1);
  const lost = min(...now) > high; // the plain sum has run away
  const [X, Y] = [(v) => at[0] + ((v + half) / (2 * half)) * at[2], (v) => at[1] + at[3] * (1 - v / high)];
  c.fillStyle = theme.line;
  if (shape) {
    c.beginPath();
    c.moveTo(X(shape[0][0]), Y(0));
    for (const [u, v] of shape) c.lineTo(X(u), Y(0) - v * at[3] * 0.92);
    c.lineTo(X(shape.at(-1)[0]), Y(0));
    c.closePath();
    c.fill();
  } else for (const u of new Set(ends)) c.fillRect(X(u) - 1.5, at[1], 3, at[3]);
  say(c, params.spin === "half" && shape ? "Density of the wave" : "Size of the wave, |φ|²", x, y + 12, theme.soft, { size: 12 });
  c.font = `12px ${SANS}`;
  legend(c, theme, [[n ? `up to ${n} meeting${n > 1 ? "s" : ""}` : "no meeting", theme.strong, 2.2], ["all of them", theme.bar, 1.6, [5, 4]]], [x, y + 29, w]);
  axes(c, theme, at, { bottom: { at: X, ticks: even(-half, half, w < 300 ? 3 : 5), name: h > 150 ? "Place, in ħ/mc" : "" }, left: { at: Y, ticks: even(0, high, h < 180 ? 2 : 4), name: "" } });
  if (lost) say(c, "the plain sum is far above this", at[0] + at[2] - 8, at[1] + 18, theme.soft, { size: 12, align: "right" });
  within(c, at, () => {
    const limit = 6 * high;
    polyline(c, z.map((u, i) => [X(u), Y(min(now[i], limit))]), theme.strong, 2.2);
    polyline(c, z.map((u, i) => [X(u), Y(all[i])]), theme.bar, 1.6, [5, 4]);
  });
}

// --- one loop -------------------------------------------------------------------------------------------------------------------------------
const WORDS = { wall: "round the wall", lines: "φ's own cloud", cloud: "the wall's cloud" };
/** φ as a double line, the wall met any number of times, and where the loop is. */
function loopDiagram(c, theme, kind, [x, y, w, h], colour) {
  const base = y + h * 0.74;
  const [a, b] = [x + w * 0.26, x + w * 0.74];
  const mid = (a + b) / 2;
  const arc = (r) => {
    c.beginPath();
    c.ellipse(mid, base, (b - a) / 2, r, 0, PI, 2 * PI);
    c.strokeStyle = colour ?? theme.ink;
    c.lineWidth = 2;
    c.stroke();
  };
  for (const d of [-1.7, 1.7]) polyline(c, [[x, base + d], [x + w, base + d]], theme.ink, 1.3);
  if (kind === "none") meeting(c, mid, base, 5, h * 0.42, theme.ink, theme.soft);
  if (kind === "wall") {
    arc(h * 0.62);
    meeting(c, mid, base, 5, h * 0.36, theme.ink, theme.soft);
  }
  if (kind === "lines") {
    arc(h * 0.4);
    for (const u of [0.1, 0.9]) meeting(c, x + w * u, base, 4.5, h * 0.4, theme.ink, theme.soft);
  }
  if (kind === "cloud") {
    const r = h * 0.17;
    const hub = base - h * 0.44;
    polyline(c, [[mid, base], [mid, hub + r]], colour, 2);
    for (const d of [-1.5, 1.5]) disc(c, mid, hub, r + d, null, theme.ink, 1.2);
    polyline(c, [[mid + r, hub], [mid + r + w * 0.12, hub]], theme.soft, 1.3, [3, 3]);
    disc(c, mid + r + w * 0.12 + 5, hub, 5, null, theme.ink, 1.3);
    const [u, d] = [mid + r + w * 0.12 + 5, 3.5];
    polyline(c, [[u - d, hub - d], [u + d, hub + d]], theme.ink, 1.2);
    polyline(c, [[u - d, hub + d], [u + d, hub - d]], theme.ink, 1.2);
  }
}
const hueOf = (theme, name) => ({ wall: theme.apart[0], stronger: theme.apart[0], spread: theme.apart[0], lines: theme.apart[1], cloud: theme.apart[2] })[name];
const shown = (which) => ["wall", "lines", "cloud"].slice(0, { wall: 1, lines: 2, all: 3 }[which]);

function loopRow(c, theme, [x, y, w, h], which) {
  if (h < 40) return;
  const list = ["none", ...shown(which)];
  const wide = min((w - 24 * (list.length - 1)) / list.length, 190);
  const from = x + (w - list.length * wide - 24 * (list.length - 1)) / 2;
  list.forEach((kind, i) => {
    const at = from + i * (wide + 24);
    loopDiagram(c, theme, kind, [at, y, wide, h - 18], hueOf(theme, kind));
    say(c, kind === "none" ? (wide > 120 ? "every meeting with the wall" : "every meeting") : (wide > 100 ? WORDS[kind] : WORDS[kind].replace("the wall's", "wall's")), at + wide / 2, y + h - 3, hueOf(theme, kind) ?? theme.soft, { size: 12, align: "center" });
    if (i) say(c, "+", at - 12, y + (h - 18) * 0.74 + 5, theme.soft, { size: 16, align: "center" });
  });
}
/** The wall as the loops see it: they push where the wall itself is not. */
function spreadOut(c, theme, [x, y, w, h], { frame }) {
  if (h < 90 || w < 120) return;
  const { halo: { z, now, all }, a, M } = frame.loop;
  const at = [x + 40, y + 24, w - 48, h - 24 - 34];
  const half = z.at(-1);
  const high = round(max(...all) * 1.02) || 1;
  const [X, Y] = [(v) => at[0] + ((v + half) / (2 * half)) * at[2], (v) => at[1] + at[3] * (1 - v / high)];
  say(c, w < 330 ? "Where the loops push" : "Where the loops round the wall push on a long wave", x, y + 12, theme.soft, { size: 12 });
  const curve = (list) => [...z.map((u, i) => [X(-u), Y(list[i])]).reverse(), ...z.map((u, i) => [X(u), Y(list[i])])];
  within(c, at, () => {
    const line = curve(now);
    c.globalAlpha = 0.3;
    c.fillStyle = theme.apart[0];
    c.beginPath();
    c.moveTo(line[0][0], Y(0));
    for (const p of line) c.lineTo(...p);
    c.lineTo(line.at(-1)[0], Y(0));
    c.closePath();
    c.fill();
    c.globalAlpha = 1;
    polyline(c, curve(all), theme.bar, 1.2, [4, 4]);
    polyline(c, line, theme.apart[0], 2.4);
    c.fillStyle = theme.strong;
    for (const u of new Set([-a, a])) c.fillRect(X(u) - 1.5, at[1], 3, at[3]);
  });
  axes(c, theme, at, { bottom: { at: X, ticks: even(-half, half, w < 300 ? 3 : 5), name: "Place, in ħ/mc" }, left: { at: Y, ticks: upTo(high), name: w < 300 ? "" : "Push, in m²c²/ħ²" } });
  const reach = 1 / (1 + M);
  if (at[3] > 90 && X(a + reach) + 80 < at[0] + at[2]) {
    const mark = at[1] + 16;
    polyline(c, [[X(a), mark], [X(a + reach), mark]], theme.ink, 1.4);
    say(c, "ħ/(m + M)c", X(a + reach) + 6, mark + 4, theme.ink, { size: 12 });
  }
}
/** What each loop does to the chance to get through, as bars, and all of them against the momentum. */
function effects(c, theme, [x, y, w, h], { frame, params }) {
  if (h < 90 || w < 150) return;
  const { parts, curve, top } = frame.loop;
  const list = [["wall", "Loops round the wall", parts.wall], ["stronger", "  as if it were stronger", parts.stronger], ["spread", "  as it is spread out", parts.spread]];
  if (params.loops !== "wall") list.push(["lines", "φ's own cloud", parts.lines]);
  if (params.loops === "all") list.push(["cloud", "The wall's cloud", parts.cloud]);
  if (list.length > 3) list.push(["all", "In all", parts.all]);
  const line = 19;
  say(c, "Change of the chance to get through", x, y + 12, theme.soft, { size: 12 });
  const names = min(170, 0.5 * w);
  const most = max(...list.map(([, , v]) => abs(v)), 1e-9);
  const zero = x + names + 0.5 * (w - names);
  const reach = 0.5 * (w - names) - 56;
  list.forEach(([key, words, v], i) => {
    const base = y + 33 + i * line;
    const minor = words.startsWith(" ");
    say(c, words.trim(), x + (minor ? 14 : 0), base, minor ? theme.soft : theme.ink, { size: 12, weight: key === "all" ? "600" : "" });
    c.globalAlpha = minor ? 0.5 : 1;
    c.fillStyle = hueOf(theme, key) ?? theme.strong;
    const long = (v / most) * max(reach, 8);
    c.fillRect(min(zero, zero + long), base - 9, max(abs(long), 1), 10);
    c.globalAlpha = 1;
    say(c, change(v), zero + (v < 0 ? long - 5 : long + 5), base, minor ? theme.soft : theme.ink, { size: 12, align: v < 0 ? "right" : "left" });
  });
  polyline(c, [[zero, y + 20], [zero, y + 27 + (list.length - 1) * line + 11]], theme.rule, 1);
  const from = y + 33 + list.length * line + 12;
  const at = [x + 46, from + 4, w - 54, y + h - from - 38];
  if (at[3] < 46) return;
  const all = curve.flatMap((it) => [it.stronger, it.all]);
  const [low, high] = [min(0, ...all), max(0, ...all)];
  const step = round((high - low) / 4);
  const [d, u] = [floor(low / step + 1e-9) * step, ceil(high / step - 1e-9) * step];
  const [X, Y] = [(p) => at[0] + (p / top) * at[2], (v) => at[1] + (at[3] * (u - v)) / (u - d)];
  const ticks = Array.from({ length: Math.round((u - d) / step) + 1 }, (_, i) => d + i * step).map((v) => [v, `${signed(100 * v, 100 * step < 0.95 ? 1 : 0, "+")}%`]);
  c.font = `12px ${SANS}`;
  axes(c, theme, at, { bottom: { at: X, ticks: even(0, top, 5), name: w < 260 ? "p / mc" : "Momentum, in mc" }, left: { at: Y, ticks, name: "" } });
  within(c, at, () => {
    polyline(c, [[at[0], Y(0)], [at[0] + at[2], Y(0)]], theme.rule, 1);
    polyline(c, curve.map((it) => [X(it.p), Y(it.stronger)]), theme.apart[0], 1.4, [4, 4]);
    polyline(c, curve.map((it) => [X(it.p), Y(it.all)]), theme.strong, 2.2);
    polyline(c, [[X(frame.p), at[1]], [X(frame.p), at[1] + at[3]]], theme.rule, 1, [2, 3]);
  });
  disc(c, X(frame.p), Y(parts.stronger + parts.rest), 4.5, theme.strong, theme.paper, 1.5);
}

export function draw(c, state) {
  const { theme, params, frame } = state;
  const at = layoutOf(state);
  if (frame.loop) {
    loopRow(c, theme, at.row, params.loops);
    spreadOut(c, theme, at.first, state);
    effects(c, theme, at.second, state);
    return;
  }
  rowOf(c, theme, at.row, frame);
  plane(c, theme, at.first, state);
  waves(c, theme, at.second, state);
}

/** The chance to get through against the momentum: exact, up to n diagrams, and where the series fails. With loops: without and with them. */
export function chart(c, { frame, theme, w, h }) {
  const { map: { p: ps, exact, series, grows, fails, climb }, n, loop } = frame;
  const top = loop ? loop.top : frame.map.top;
  const low = h < 190;
  const at = [low ? 26 : 40, 20, w - (low ? 34 : 50), h - (low ? 38 : 54)];
  const [X, Y] = [(p) => at[0] + (p / top) * at[2], (v) => at[1] + at[3] * (1 - v / 1.12)];
  say(c, low ? "|T|² against momentum, in mc" : "Chance to get through, |T|²", at[0], 13, theme.soft, { size: 12 });
  if (!loop && fails > 0) {
    c.fillStyle = theme.line;
    c.globalAlpha = 0.6;
    for (let i = 0, from = null; i <= ps.length; i++) { // two walls can leave islands inside where it does not fail
      const on = grows[i] > 1;
      const between = i === 0 ? 0 : i === ps.length ? top : ps[i - 1] + ((ps[i] - ps[i - 1]) * (1 - grows[i - 1])) / (grows[i] - grows[i - 1] || 1);
      if (on && from === null) from = between;
      if (!on && from !== null) {
        c.fillRect(X(from), at[1], X(between) - X(from), at[3]);
        from = null;
      }
    }
    c.globalAlpha = 1;
    if (X(fails) - X(0) > 96) say(c, "the series fails", X(0) + 7, at[1] + 15, theme.ink, { size: 12 });
  }
  c.font = `12px ${SANS}`;
  axes(c, theme, at, { bottom: { at: X, ticks: even(0, top, 5), name: low ? "" : "Momentum, in mc" }, left: { at: Y, ticks: [[0, "0"], [0.5, "0.5"], [1, "1"]], name: "" } });
  within(c, at, () => {
    if (!loop && climb && climb < top) polyline(c, [[X(climb), at[1]], [X(climb), at[1] + at[3]]], theme.rule, 1, [5, 4]);
    if (loop) {
      polyline(c, loop.curve.map((it) => [X(it.p), Y(it.bare)]), theme.bar, 1.6, [5, 4]);
      polyline(c, loop.curve.map((it) => [X(it.p), Y(it.T2)]), theme.strong, 2.2);
    } else {
      polyline(c, ps.map((p, i) => [X(p), Y(min(series[n][i], 9))]), theme.bar, 1.6);
      polyline(c, ps.map((p, i) => [X(p), Y(exact[i])]), theme.strong, 2.2);
    }
    disc(c, X(frame.p), Y(loop ? loop.T2 : frame.T2), 4.5, theme.strong, theme.paper, 1.5);
  });
}
