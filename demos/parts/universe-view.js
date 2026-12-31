// The pictures of demos/universe.js: the particles by their charge with a pair of scales for each condition, the strengths of the forces against energy, the
// Lagrangian, and with universe-groups.js and clumping.js all symmetry groups and matter as it clumps, and with galaxy-view.js a galaxy that turns. And what a hand can do in them: pull a particle up and down, drag one in from the tray or out again, tap a pair of scales, pull at a strength.

import { axes, power } from "../kit/axes.js";
import { SANS, SERIF, disc, polyline } from "../kit/draw.js";
import { gentle } from "../kit/gentle.js";
import { lagrangian, said, verdict } from "./universe.js";
import { drawKey, huesOf, keyHigh, single, stripes } from "./universe-colours.js";
import { drawClumping } from "./clumping.js";
import { distanceAt, drawGalaxy } from "./galaxy-view.js";
import { drawGroups, forceFor, groupAt, groupBeside } from "./universe-groups.js";
import { Fraction } from "../../js/gauge.js";

const { PI, abs, ceil, cos, floor, hypot, max, min, round, sin, sqrt } = Math;
const clamp = (v, a, b) => min(max(v, a), b);

// --- small things to draw -------------------------------------------------------------------------------------------------------
function box(c, x, y, w, h, r, fill, edge, width = 1, dash = []) {
  c.beginPath();
  c.arc(x + r, y + r, r, PI, 1.5 * PI);
  c.arc(x + w - r, y + r, r, 1.5 * PI, 2 * PI);
  c.arc(x + w - r, y + h - r, r, 0, 0.5 * PI);
  c.arc(x + r, y + h - r, r, 0.5 * PI, PI);
  c.closePath();
  if (fill) { c.fillStyle = fill; c.fill(); }
  if (edge) { c.strokeStyle = edge; c.lineWidth = width; c.setLineDash(dash); c.stroke(); c.setLineDash([]); }
}
/** Words cut to a width. */
function fitted(c, text, wide) {
  if (c.measureText(text).width <= wide) return text;
  let end = text.length;
  while (end > 1 && c.measureText(`${text.slice(0, end)}…`).width > wide) end--;
  return `${text.slice(0, end).trimEnd()}…`;
}
/** The states of a field as dots: those of the first force side by side, those of the others below each other. Rings for the mirror image of a representation. `hues` has a colour for each. */
function dots(c, { reps, scalar }, first, x, y, w, h, ink, hues) {
  const across = reps.find((r) => r.force === first)?.dim ?? 1;
  const down = reps.filter((r) => r.force !== first).reduce((s, r) => s * r.dim, 1);
  let [cols, rows] = [across, down];
  if (down === 1 && across > 5) cols = across === 10 ? 5 : ceil(sqrt(across * 1.4)), rows = ceil(across / cols);
  if (across === 1 && down > 4) rows = ceil(sqrt(down)), cols = ceil(down / rows);
  if (cols > 9 || rows > 6) {
    c.fillStyle = single(hues) ?? ink;
    c.font = `600 13px ${SANS}`;
    c.textAlign = "center";
    c.fillText(fitted(c, reps.map((r) => r.text).join("×"), w), x + w / 2, y + h / 2 + 5);
    return;
  }
  const step = min(w / cols, h / rows, 11);
  const r = clamp(step * 0.33, 1, 3.4);
  const ring = (reps.find((p) => p.force === first) ?? reps[0])?.barred;
  let left = across * down;
  for (let j = 0; j < rows; j++) {
    for (let i = 0; i < cols && left > 0; i++, left--) {
      const colour = hues?.[j * cols + i] ?? ink;
      const [px, py] = [x + w / 2 + (i - (cols - 1) / 2) * step, y + h / 2 + (j - (rows - 1) / 2) * step];
      if (scalar) {
        c.fillStyle = c.strokeStyle = colour;
        c.lineWidth = 1.2;
        if (ring) c.strokeRect(px - r * 0.85, py - r * 0.85, 1.7 * r, 1.7 * r);
        else c.fillRect(px - r * 0.85, py - r * 0.85, 1.7 * r, 1.7 * r);
      } else if (ring) disc(c, px, py, r * 0.92, null, colour, 1.2);
      else disc(c, px, py, r, colour);
    }
  }
}
const MACRON = "\u0304";
const SLIM = { "|": 0.2, "′": 0.24, "(": 0.33, ")": 0.33, ".": 0.25, ",": 0.25, "/": 0.28, " ": 0.25, i: 0.28, j: 0.28, "½": 0.75, "¼": 0.75, "+": 0.68, "−": 0.68, "=": 0.68, W: 0.94, ℓ: 0.42, ℒ: 1.25, ᶜ: 0.3 };
/** How wide words are. A still has no letters to measure and takes all for equally wide, which is too rough for maths, so there each has its usual width in a serif. */
function widthOf(c, text, size) {
  if (c.measureText("iiii").width !== c.measureText("WWWW").width) return c.measureText(text).width;
  return size * [...text].reduce((s, ch) => s + (SLIM[ch] ?? (/[A-Zℒ]/u.test(ch) ? 0.7 : 0.5)), 0);
}
/** A line of maths, in which ^ and _ raise and lower the letter or the {…} behind them. Gives its width; `ink` null only measures. */
function maths(c, text, x, y, size, ink) {
  const at = { x, up: x, down: x };
  for (const part of text.match(/[\^_](?:\{[^}]*\}|.)|[^\^_]+/gu) ?? []) {
    const key = { "^": "up", _: "down" }[part[0]];
    const words = (key ? part.slice(1).replace(/^\{|\}$/gu, "") : part).normalize("NFD"); // a letter and its bar apart
    const high = key ? 0.68 * size : size;
    c.font = `${high}px ${SERIF}`;
    if (!key) at.x = max(at.x, at.up, at.down);
    const from = key ? at[key] : at.x;
    const body = words.trimStart(); // an SVG drops a space at the start
    if (ink && body) {
      c.fillStyle = ink;
      const [left, base] = [from + widthOf(c, " ", high) * (words.length - body.length), y + { up: -0.38, down: 0.2, undefined: 0 }[key] * size];
      c.fillText(body.replaceAll(MACRON, ""), left, base);
      for (let k = body.indexOf(MACRON); k > 0; k = body.indexOf(MACRON, k + 1)) { // a bar over a letter is drawn, as few fonts put it in the right place
        const before = body.slice(0, k).replaceAll(MACRON, "");
        const [end, wide] = [left + widthOf(c, before, high), widthOf(c, before.at(-1), high)];
        const up = base - (/[a-ceg-jm-su-zνψφ]/u.test(before.at(-1)) ? 0.56 : 0.8) * high;
        polyline(c, [[end - 0.9 * wide, up], [end, up]], ink, max(1, high / 16));
      }
    }
    const to = from + widthOf(c, words.replaceAll(MACRON, ""), high);
    if (key) at[key] = to; else at.x = at.up = at.down = to;
  }
  return max(at.x, at.up, at.down) - x;
}

// --- where things are ------------------------------------------------------------------------------------------------------------
/** What a picture leaves free at the bottom: what lies on it there, and the key of its colours. */
const under = (state) => (state.room ?? 0) + (state.keyless ? 0 : keyHigh(state));
/** The parts of the first picture: the particles, the tray under them, and the scales. */
export function layout(state) {
  const { frame, w, h, head = 0, hands } = state;
  const room = under(state);
  const scales = frame.conditions.length;
  const [top, bottom] = [head + 6, h - room - (room && w < 600 ? 4 : 0) - 6];
  const high = bottom - top;
  const title = w < 520 ? 26 : 34;
  const beside = w > 1.2 * high && w >= 420;
  const tray = hands ? (high < 330 ? 44 : 54) : 0;
  if (beside) {
    const wide = round(w * (w > 900 ? 0.56 : 0.52));
    return { title: [12, top, w - 24, title], map: [12, top + title, wide - 20, high - title - tray - (tray && 8)], tray: tray ? [12, bottom - tray, wide - 20, tray] : null, scales: [wide + 6, top + title, w - wide - 18, high - title] };
  }
  const below = clamp((high - title - tray) * (scales > 6 ? 0.5 : 0.42), 90, 340);
  return { title: [10, top, w - 20, title], map: [10, top + title, w - 20, high - title - below - tray - 14], tray: tray ? [10, bottom - below - tray - 6, w - 20, tray] : null, scales: [10, bottom - below, w - 20, below] };
}
const MARGIN = 40; // for the numbers of the axis
/** The largest charge that the picture has room for. */
const reachOf = (fields, axis) => (axis ? max(1, ...fields.map((f) => abs(f.charges[axis].value))) * 1.28 + 0.12 : 1);
/** Where each particle stands, as { id: [x, y] } of its middle, and how large they are. */
export function places(state) {
  const { frame: { fields, axis, order: ids, touched }, keep } = state;
  const { map: [x, y, w, h] } = layout(state);
  const n = max(ids.length, 1); // those that are still to come have their places already
  if (!touched) keep.x = keep.dropped = null;
  if (keep.dropped) { // what a hand has just put in stays where it was let go
    const id = ids.find((it) => !keep.dropped.there.includes(it));
    if (id) { (keep.x ??= {})[id] = keep.dropped.x; keep.dropped = null; }
  }
  const left = axis ? MARGIN : 0;
  const size = { w: clamp((w - left) / n - 6, 38, 66), h: clamp(h / 6, 32, 50) };
  const reach = keep.range ?? reachOf(fields, axis);
  const at = (q) => y + h / 2 - (q / reach) * (h / 2 - 4);
  const inner = w - left - size.w - 4;
  const out = {};
  if (!axis) {
    const cols = max(1, min(n, floor((w + 6) / (size.w + 10))));
    const rows = ceil(n / cols);
    fields.forEach((f) => {
      const k = ids.indexOf(f.id);
      const own = floor(k / cols) === rows - 1 ? n - cols * (rows - 1) : cols;
      out[f.id] = [x + w / 2 + ((k % cols) - (own - 1) / 2) * (size.w + 14), y + h / 2 + (floor(k / cols) - (rows - 1) / 2) * (size.h + 12)];
    });
  } else {
    const cols = max(1, min(n, floor(inner / (size.w + 5)) + 1));
    const taken = [];
    const put = (f) => keep.x?.[f.id] !== undefined;
    [...fields.filter(put), ...fields.filter((f) => !put(f))].forEach((f) => {
      const k = ids.indexOf(f.id);
      const py = clamp(at(f.shown?.[axis] ?? f.charges[axis].value), y + size.h / 2, y + h - size.h / 2);
      const spot = (i) => x + left + size.w / 2 + 2 + (cols > 1 ? (i * inner) / (cols - 1) : inner / 2);
      const wish = n > cols ? k % cols : k;
      const order = Array.from({ length: cols }, (_, i) => (wish + i) % cols);
      const gap = (i) => min(...taken.filter(([tx]) => abs(tx - spot(i)) < size.w).map(([, ty]) => abs(ty - py)), Infinity);
      const best = order.find((i) => gap(i) >= size.h + 3) ?? order.reduce((a, b) => (gap(b) > gap(a) ? b : a));
      const px = put(f) ? x + left + size.w / 2 + clamp(keep.x[f.id], 0, 1) * inner : spot(best);
      taken.push([px, py]);
      out[f.id] = [px, py];
    });
  }
  return { at: out, size, reach, y: at, inner: [x + left + size.w / 2, inner], charge: (py) => (-(py - y - h / 2) / (h / 2 - 4)) * reach };
}
/** What lies in the tray, each as { …, box }. */
function trayed(state) {
  const { tray: area } = layout(state);
  if (!area) return [];
  const [x, y, w, h] = area;
  const { tray } = state.frame;
  const words = w > 430 ? 66 : 0;
  const each = min((w - words) / tray.length, 74);
  return tray.map((it, k) => ({ ...it, box: [x + words + k * each + 2, y + 3, each - 4, h - 6] }));
}
/** The pairs of scales, each as { …, box }. */
export function scaled(state) {
  const { scales: [x, y, w, h] } = layout(state);
  const all = state.frame.conditions;
  if (!all.length) return [];
  let best = null;
  for (let cols = 1; cols <= 6; cols++) {
    const rows = ceil(all.length / cols);
    const [a, b] = [w / cols, h / rows];
    const good = min(a / 1.35, b);
    if (!best || good > best.good + 0.5) best = { good, cols, rows, a, b };
  }
  const { cols, a } = best;
  const b = min(best.b, 210);
  const from = y + max(0, (h - b * best.rows) / 2);
  return all.map((it, k) => ({ ...it, box: [x + (k % cols) * a, from + floor(k / cols) * b, a, b] }));
}
const inside = ([x, y, w, h], p, more = 0) => p.x >= x - more && p.y >= y - more && p.x <= x + w + more && p.y <= y + h + more;

// --- the first picture -----------------------------------------------------------------------------------------------------------
/** A short line for each force that something is about, in the force's colour. */
function marks(c, names, hues, theme, x, y) {
  names.forEach((name, k) => { const px = x + (k - (names.length - 1) / 2) * 11; polyline(c, [[px - 4, y], [px + 4, y]], hues.force(name) ?? theme.ink, 3); });
}
const feltBy = (field) => [...field.reps.map((r) => r.force), ...Object.keys(field.charges ?? {}).filter((name) => field.charges[name].value !== 0)];
/** A moon beside what could be dark matter. */
function moon(c, x, y, r, theme) {
  c.beginPath();
  c.arc(x, y, r, 0.35 * PI, 1.65 * PI);
  c.arc(x + 0.62 * r, y, 0.9 * r, 1.42 * PI, 0.58 * PI, true);
  c.closePath();
  c.fillStyle = theme.strong;
  c.fill();
}
function chip(c, field, [x, y], size, first, { theme, hues, lit, dim, held, words, age = 1 }) {
  const grow = held ? 1.08 : 0.4 + 0.6 * min(1, age);
  const [w, h] = [size.w * grow, size.h * grow];
  c.globalAlpha = dim ? 0.38 : min(1, max(age, 0.02));
  box(c, x - w / 2, y - h / 2, w, h, 8, theme.paper, lit ? theme.strong : theme.rule, lit ? 2 : 1.2, field.scalar ? [4, 3] : []);
  const ink = lit ? theme.strong : theme.ink;
  const below = 15;
  dots(c, field, first, x - w / 2 + 5, y - h / 2 + 3, w - 10, h - below - 4, ink, hues?.states(field));
  if (hues?.felt) marks(c, feltBy(field), hues, theme, x, y - h / 2 + 0.5);
  if (field.dark?.grade === "could") moon(c, x + w / 2 - 7, y - h / 2 + 8, 4.5, theme);
  c.textAlign = "center";
  c.font = `${field.scalar ? "italic " : ""}14px ${SERIF}`;
  c.fillStyle = ink;
  const name = field.id ?? "";
  const times = field.copies !== undefined && field.copies !== 1 ? `×${field.copies}` : "";
  const a = c.measureText(name).width;
  c.font = `11px ${SANS}`;
  const b = times ? c.measureText(times).width + 3 : 0;
  c.fillStyle = theme.soft;
  if (times) c.fillText(times, x + a / 2 + 1.5, y + h / 2 - 5);
  c.fillStyle = ink;
  c.font = `${field.scalar ? "italic " : ""}14px ${SERIF}`;
  c.fillText(name, x - b / 2, y + h / 2 - 5);
  if (words) {
    c.font = `600 12px ${SANS}`;
    c.fillStyle = theme.strong;
    c.fillText(words, x, y - h / 2 - 5);
  }
  c.globalAlpha = 1;
}
/** Numbers for the axis: the charges that are there, and the whole and half ones. */
function ticks(fields, axis, reach, high) {
  const near = 13 / (high / 2 / reach);
  const out = [];
  const put = (value, text, own) => { if (abs(value) < reach && !out.some((o) => abs(o.value - value) < (own ? 1e-9 : near))) out.push({ value, text, own }); };
  for (const f of fields) if (!out.some((o) => abs(o.value - f.charges[axis].value) < near)) put(f.charges[axis].value, f.charges[axis].text, true);
  const step = reach > 6 ? ceil(reach / 5) : reach > 2.4 ? 1 : 0.5;
  for (let k = -ceil(reach / step); k <= reach / step; k++) put(k * step, step < 1 ? said(Fraction.of(`${k}/2`), true) : said(k, true), false);
  return out;
}

function stage(c, state) {
  const { frame, theme, hues, keep, hands, w } = state;
  const { fields, axis, picked, weighed, forces } = frame;
  const on = layout(state);
  const { at, size, reach, y: yOf } = places(state);
  const first = forces.find((f) => !f.abelian)?.name;
  // The verdict, over everything.
  const { short } = verdict(frame);
  const [tx, ty, tw, th] = on.title;
  c.textAlign = "left";
  const large = clamp(w / 30, 17, 25);
  c.font = `${large}px ${SERIF}`;
  c.fillStyle = theme.strong;
  c.fillText(short, tx, ty + th - 10);
  const tipped = frame.conditions.filter((q) => !q.ok).length;
  const used = c.measureText(short).width;
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  const count = frame.conditions.length ? (tipped ? `${tipped} of ${frame.conditions.length} scales tip` : `${frame.conditions.length} of ${frame.conditions.length} scales level`) : "";
  const could = fields.filter((f) => f.copies && f.dark?.grade === "could").map((f) => f.id);
  const dark = could.length ? `${count ? ", " : ""}${could.length > 3 ? "several" : could.join(" or ")} could be dark matter` : "";
  for (const words of [count + dark, count]) if (words && used + 24 + c.measureText(words).width < tw) { c.fillText(words, tx + used + 16, ty + th - 11); break; }

  // The particles by their charge.
  const [mx, my, mw, mh] = on.map;
  box(c, mx, my, mw, mh, 8, theme.well, null);
  c.font = `12px ${SANS}`;
  if (axis) {
    for (const { value, text, own } of ticks(fields, axis, reach, mh)) {
      const py = yOf(value);
      polyline(c, [[mx + MARGIN - 4, py], [mx + mw - 6, py]], value === 0 ? theme.rule : theme.line, value === 0 ? 1.4 : 1, own ? [] : [2, 5]);
      c.textAlign = "right";
      c.fillStyle = own ? theme.ink : theme.soft;
      c.fillText(text, mx + MARGIN - 9, py + 4);
    }
    const force = forces.find((f) => f.name === axis);
    c.textAlign = "left";
    c.fillStyle = theme.soft;
    const more = forces.filter((f) => f.abelian).length > 1 && hands;
    c.fillText(`${more ? "↕ " : ""}charge ${force.short}${more ? " (tap for the next)" : ""}`, mx + 8, my + 15);
  }
  if (!fields.length) {
    c.textAlign = "center";
    c.fillStyle = theme.soft;
    c.font = `14px ${SANS}`;
    c.fillText(hands ? "Nothing here yet. Drag particles in from below." : "Nothing here yet", mx + mw / 2, my + mh / 2 - 10);
  }
  const scale = weighed && frame.conditions.find((q) => q.id === weighed);
  const holding = keep.held?.id;
  const order = [...fields].sort((a, b) => (a.id === picked || a.id === holding) - (b.id === picked || b.id === holding));
  for (const f of order) {
    const share = scale?.shares.find((s) => s.field === f.id);
    const spot = f.id === holding && keep.held.moved ? [keep.held.x, keep.held.y] : at[f.id];
    chip(c, f, spot, size, first, { theme, hues, lit: f.id === picked, held: f.id === holding, dim: Boolean(scale && !share && !f.scalar) || Boolean(scale && f.scalar), words: share?.text, age: f.age });
  }
  if (on.tray) {
    const [bx, by, bw, bh] = on.tray;
    const out = keep.held?.id && keep.held.out;
    box(c, bx, by, bw, bh, 8, out ? theme.veil(0.14) : null, out ? theme.strong : theme.line, 1, [5, 4]);
    c.font = `12px ${SANS}`;
    c.fillStyle = theme.soft;
    if (keep.held?.id) {
      c.textAlign = "center";
      c.fillStyle = out ? theme.strong : theme.soft;
      c.fillText("Drop it here to take it out", bx + bw / 2, by + bh / 2 + 4);
    } else {
      c.textAlign = "left";
      if (bw > 430) {
        c.fillText("Drag one", bx + 9, by + bh / 2 - 3);
        c.fillText("in", bx + 9, by + bh / 2 + 12);
      }
      trayed(state).forEach((it, k) => {
        const [x, y, a, b] = it.box;
        box(c, x, y, a, b, 7, keep.near === k ? theme.veil(0.12) : theme.paper, theme.rule, 1, it.scalar ? [4, 3] : []);
        const words = it.scalar ? "scalar" : !it.reps.length ? "alone" : it.twin ? forces.find((f) => f.name === it.reps[0].force).short : "";
        dots(c, it, first, x + 4, y + 3, a - 8, b - (words ? 17 : 6), theme.ink, hues?.states(it));
        if (words) {
          c.textAlign = "center";
          c.font = `11px ${SANS}`;
          c.fillStyle = theme.soft;
          c.fillText(words, x + a / 2, y + b - 5);
        }
      });
      if (keep.held?.tray !== undefined && keep.held.moved) chip(c, { ...trayed(state)[keep.held.tray], id: "" }, [keep.held.x, keep.held.y], size, first, { theme, hues, lit: true, held: true });
    }
  }
  const all = scaled(state);
  for (const it of all) balance(c, it, state, first);
  if (!all.length) {
    const [x, y, a, b] = on.scales;
    c.textAlign = "center";
    c.font = `14px ${SANS}`;
    c.fillStyle = theme.soft;
    c.fillText("No scale here could tip", x + a / 2, y + b / 2);
  }
}

/** One pair of scales with what lies on it. */
function balance(c, it, { frame: { fields, picked, weighed, tilt }, theme, hues }) {
  const [x, y, w, h] = it.box;
  const chosen = it.id === weighed;
  if (chosen) box(c, x + 3, y + 2, w - 6, h - 4, 8, theme.well, theme.rule);
  const small = h < 92;
  c.textAlign = "center";
  c.font = `${small ? 11 : 13}px ${SANS}`;
  c.fillStyle = it.ok ? theme.soft : theme.strong;
  c.fillText(fitted(c, it.label, w - 8), x + w / 2, y + (small ? 13 : 19));
  if (hues?.felt) marks(c, [...new Set(it.factors)], hues, theme, x + w / 2, y + (small ? 19 : 27));
  const angle = tilt[it.id] ?? 0;
  const foot = y + h - (small ? 17 : 26);
  const arm = min(w * 0.33, 78, 1.1 * h);
  const middle = [x + w / 2, foot - max(7, 0.17 * h)];
  // The post and its foot.
  polyline(c, [middle, [middle[0], foot]], theme.rule, 2);
  polyline(c, [[middle[0] - arm * 0.35, foot], [middle[0] + arm * 0.35, foot]], theme.rule, 2);
  const ends = [-1, 1].map((s) => [middle[0] + s * arm * cos(angle), middle[1] + s * arm * sin(angle)]);
  polyline(c, ends, it.ok ? theme.ink : theme.strong, small ? 2 : 2.5);
  disc(c, ...middle, small ? 2.5 : 3.5, theme.ink);
  // What lies on each side, stacked, as high as it weighs.
  const heavy = it.kind === "global" ? max(ceil(it.value / 2), 1) : max(it.left, it.right, 1e-9);
  const most = middle[1] - y - (small ? 19 : 30) - arm * (small ? 0.12 : 0.2);
  const wide = arm * (small ? 0.8 : 0.72);
  ends.forEach(([ex, ey], side) => {
    const own = it.kind === "global" ? pairs(it, side) : it.shares.filter((s) => (s.value > 0) === (side === 1)).map((s) => ({ ...s, value: abs(s.value) }));
    let base = ey - 1.5;
    for (const s of own) {
      const high = max((s.value / heavy) * most, 1.5);
      const mine = s.field === picked;
      const all = hues?.states(fields.find((f) => f.id === s.field)) ?? [null];
      let left = ex - wide / 2;
      for (const [hue, n] of stripes(all)) { // as many parts of its width as it has states of a kind
        c.fillStyle = hue ?? (mine ? theme.strong : theme.bar);
        c.fillRect(left, base - high + 0.8, (wide * n) / all.length, max(high - 1, 0.8));
        left += (wide * n) / all.length;
      }
      if (mine && all[0] !== null) box(c, ex - wide / 2, base - high + 0.8, wide, max(high - 1, 2), 1, null, theme.strong, 2);
      if (high > 12 && s.name !== "") {
        c.font = `12px ${SERIF}`;
        c.fillStyle = theme.paper;
        c.textAlign = "center";
        c.fillText(fitted(c, s.name ?? s.field, wide - 2), ex, base - high / 2 + 4);
      }
      base -= high;
    }
  });
  c.textAlign = "center";
  c.font = `${it.ok ? "" : "600 "}${small ? 11 : 13}px ${SANS}`;
  c.fillStyle = it.ok ? theme.soft : theme.strong;
  const sum = it.kind === "global" ? `${it.sum}: ${it.ok ? "even" : "odd"}` : it.ok ? "0" : it.sum;
  c.fillText(sum, x + w / 2, y + h - (small ? 4 : 7));
}
/** Doublets dealt out to both sides in turn, so that only an odd one tips the beam. */
function pairs({ value, shares }, side) {
  const half = side === 1 ? ceil(value / 2) : floor(value / 2);
  const all = shares.reduce((s, it) => s + it.value, 0) || 1;
  return shares.map((s) => ({ field: s.field, value: (s.value * half) / all }));
}

// --- the strengths of the forces -------------------------------------------------------------------------------------------------
const DASHES = [[], [9, 5], [2, 4], [12, 4, 2, 4], [5, 3], [1, 6]];
/** The chart's frame and what its axes stand for. */
export function charted(state) {
  const { frame, params, w, h, head = 0 } = state;
  const room = under(state);
  const { lines, at, top } = frame;
  const small = h - head - room < 170;
  const size = small ? [34, head + 8, w - 34 - 46, h - head - room - 8 - 20] : [58, head + 32, w - 58 - 92, h - head - room - 32 - 48];
  const low = at - 4 < 0 ? max(at - 4, -2) : at - 4;
  const by = (name) => (params.charges !== "written" && frame.scales?.[name]?.value) || 1;
  const starts = frame.forces.map((f) => f.inverse * by(f.name));
  const high = clamp(ceil((max(...starts, 30) * 1.18) / 10) * 10, 40, 250);
  const [x, y, a, b] = size;
  return { size, small, low, top, high, by, x: (l) => x + ((l - low) / (top - low)) * a, y: (v) => y + b - (v / high) * b, value: (py) => ((y + b - py) / b) * high, lines };
}
function strengths(c, state) {
  const { frame, theme, hues, keep, hands } = state;
  const on = charted(state);
  const { size: [x, y, a, b], small, low, top, high, by } = on;
  c.font = `${small ? 11 : 13}px ${SANS}`;
  const every = ceil((top - low) / (small ? 4 : 8));
  const marks = [];
  for (let l = ceil(low); l <= top; l++) if (l % every === 0) marks.push([l, power(l)]);
  const up = high > 120 ? 40 : 20;
  const levels = Array.from({ length: floor(high / up) + 1 }, (_, k) => [k * up, String(k * up)]);
  axes(c, theme, on.size, { bottom: { at: on.x, ticks: marks, name: small ? null : "Energy in GeV" }, left: { at: on.y, ticks: levels, name: small ? null : "Weakness 1/α" } });
  c.save();
  c.beginPath();
  c.rect(x, y, a, b);
  c.clip();
  if (!small) polyline(c, [[on.x(frame.at), y], [on.x(frame.at), y + b]], theme.line, 1, [3, 4]);
  const { gravity } = frame;
  const falls = gravity.points?.filter(([l, v]) => l <= top + 0.3 && v <= 1.3 * high);
  if (gravity.end !== null && gravity.end < top) { // where gravity is as strong as can be nobody knows what holds
    const from = on.x(gravity.end);
    c.fillStyle = theme.veil(0.07);
    c.fillRect(from, y, x + a - from, b);
    if (!small && x + a - from > 120) {
      c.textAlign = "center";
      c.fillStyle = theme.soft;
      c.fillText("Nobody knows", (from + x + a) / 2, y + b / 2 - 4);
      c.fillText("what holds here", (from + x + a) / 2, y + b / 2 + 13);
    }
  }
  if (falls?.length > 1) polyline(c, falls.map(([l, v]) => [on.x(l), on.y(v)]), theme.strong, small ? 1.5 : 2.5);
  frame.lines.forEach(({ name, points }, k) => {
    const lit = keep.pull?.name === name || keep.over === name;
    polyline(c, points.map(([l, v]) => [on.x(l), on.y(v * by(name))]), hues?.force(name) ?? (lit ? theme.strong : theme.ink), lit ? 3 : small ? 1.5 : 2, DASHES[k % DASHES.length]);
    const [l, v] = points.at(-1);
    if (l < top && v * by(name) > 0.02 * high) for (const s of [-4, 4]) polyline(c, [[on.x(l) - 4, on.y(v * by(name)) - s], [on.x(l) + 4, on.y(v * by(name)) + s]], theme.strong, 1.5); // it ends here
  });
  c.restore();
  // Each line's name at its right end, moved apart where they would cover each other.
  const ends = frame.lines.map(({ name, points }) => {
    const inner = points.map(([l, v]) => [l, v * by(name)]);
    const cut = at(inner, top);
    if (inner.at(-1)[0] >= top && cut > 0 && cut <= high) return { name, px: x + a + 6, py: on.y(cut), away: "left" };
    return { name, ...leaves(inner, on, frame.at) };
  });
  if (falls?.length > 1) {
    const [l] = falls.at(-1);
    const cut = l >= top - 0.05 ? at(falls, top) : null;
    ends.push(cut !== null && cut > 0 ? { name: "gravity", px: x + a + 6, py: on.y(cut), away: "left" } : { name: "gravity", px: on.x(gravity.end) + 6, py: y + b - 14, away: "start" });
  }
  const side = ends.filter((e) => e.away === "left").sort((p, q) => p.py - q.py);
  for (let i = 1; i < side.length; i++) side[i].py = max(side[i].py, side[i - 1].py + (small ? 11 : 15));
  c.font = `${small ? 11 : 13}px ${SANS}`;
  for (const e of ends) {
    c.textAlign = e.away;
    c.fillStyle = (e.name === "gravity" ? null : hues?.force(e.name)) ?? theme.ink;
    c.fillText(fitted(c, e.name === "gravity" ? "gravity" : frame.forces.find((f) => f.name === e.name).short, small ? 42 : 86), e.px, e.py + 4);
  }
  if (small) return;
  const meet = state.params.charges === "written" ? frame.meet.filter((m) => ![m.one, m.two].some((n) => frame.forces.find((f) => f.name === n).abelian)) : frame.meet; // with no size for a charge, where its line crosses another means nothing
  for (const { log10, inverse } of meet) if (inverse > 0 && inverse < high) disc(c, on.x(log10), on.y(inverse), 5, null, theme.strong, 1.5);
  if (meet.length) {
    c.textAlign = "left";
    c.font = `12px ${SANS}`;
    c.fillStyle = theme.soft;
    const three = meet.map((m) => `${pairOf(frame, m)} at ${power(round(m.log10))} GeV`);
    const one = frame.forces.length > 2 && meet.length > 2 && max(...meet.map((m) => m.log10)) - min(...meet.map((m) => m.log10)) < 0.25;
    c.fillText(fitted(c, one ? "They meet in one point" : `Equal: ${three.slice(0, 3).join(", ")}`, a), x, y - 9);
  }
  if (hands) {
    for (const f of frame.forces) {
      const v = f.inverse * by(f.name);
      disc(c, on.x(frame.at), on.y(min(v, high)), keep.pull?.name === f.name ? 9 : 7, theme.paper, theme.strong, 2);
    }
  }
  const scaled_ = frame.scales && state.params.charges !== "written" && Object.entries(frame.scales).filter(([, s]) => s.text !== "1");
  if (scaled_?.length) {
    c.font = `12px ${SANS}`;
    c.textAlign = "right";
    c.fillStyle = theme.soft;
    c.fillText(scaled_.map(([n, s]) => `${frame.forces.find((f) => f.name === n).short}: 1/α × ${s.text}`).join(", "), min(x + a, falls?.length > 1 ? on.x(falls[0][0]) : Infinity) - 8, y + 16);
  }
  if (gravity.why) {
    c.font = `12px ${SANS}`;
    c.textAlign = "right";
    c.fillStyle = theme.soft;
    c.fillText("No line for this gravity", x + a - 8, y + (scaled_?.length ? 32 : 16));
  }
}
const pairOf = (frame, { one, two }) => [one, two].map((n) => frame.forces.find((f) => f.name === n).short).join(" and ");
/** The height of a line made of straight pieces. */
function at(points, l) {
  const k = clamp(points.findIndex(([x]) => x >= l), 1, points.length - 1);
  const [[a, v], [b, u]] = [points[k - 1], points[k]];
  return a === b ? v : v + ((u - v) * (l - a)) / (b - a);
}
/** Where a line that ends above or below the picture has its name: beside its start. */
function leaves(points, on, start) {
  const v = clamp(at(points, start), on.high * 0.04, on.high * 0.95);
  return { px: on.x(start) + 12, py: on.y(v) - 11, away: "start" };
}

// --- the Lagrangian -------------------------------------------------------------------------------------------------------------
/** The lines of the Lagrangian with where each stands. */
export function written(c, state) {
  const { frame, w, h, head = 0 } = state;
  const room = under(state);
  const lines = lagrangian(frame);
  const [x, y, a, b] = [w < 520 ? 12 : 24, head + 8, w - (w < 520 ? 24 : 48), h - head - room - 16];
  const wide = max(...lines.map((l) => maths(c, l.math, 0, 0, 100, null))) / 100;
  // The words stand beside the maths where there is room, and otherwise under it.
  const beside = a > 760;
  const least = beside ? 250 : 0;
  const before = 0.4 + maths(c, "ℒ =", 0, 0, 100, null) / 100; // for one of the size of the letters
  const rows = lines.map((l) => (beside || !l.words ? 1.75 : 2.7));
  const all = rows.reduce((s, v) => s + v, 0);
  // Many lines in a picture that is not wide enough for words beside them stand in two columns, or they would be too small to read.
  const half = !beside && a >= 540 && b / all < 13;
  const first = rows.findIndex((_, k) => rows.slice(0, k + 1).reduce((s, v) => s + v, 0) >= all / 2) + 1; // how many are in the first column
  const total = half ? rows.slice(0, first).reduce((s, v) => s + v, 0) : all;
  const across = half ? (a - 16) / 2 : a;
  const size = clamp(min((across - least - (beside ? 30 : 0)) / (wide + before), b / total), 7, beside ? 19 : 21);
  const lead = before * size;
  const from = y + max(0, (b - total * size) / 2);
  let py = from;
  return {
    x, lead, size, column: beside ? x + lead + wide * size + 30 : null, right: x + a,
    lines: lines.map((l, k) => {
      const second = half && k >= first;
      if (half && k === first) py = from;
      const box = [second ? x + across + 16 : x, py, across, rows[k] * size];
      py += rows[k] * size;
      return { ...l, box };
    }),
  };
}
function equation(c, state) {
  const { theme, hues, frame, keep } = state;
  const on = written(c, state);
  keep.lines = on.lines;
  c.textAlign = "left";
  maths(c, "ℒ =", on.x, on.lines[0].box[1] + 1.15 * on.size, on.size, theme.strong);
  for (const l of on.lines) {
    const [bx, by, bw, bh] = l.box;
    const lit = l.field && l.field === frame.picked;
    if (lit || (keep.line && keep.line === (l.field ?? l.force))) box(c, bx + on.lead - 6, by, bw - on.lead + 6, bh - 0.12 * on.size, 5, theme.well, lit ? theme.rule : null);
    c.textAlign = "left";
    const ink = lit ? theme.strong : theme.ink;
    const [mx, my] = [bx + on.lead, by + 1.15 * on.size];
    const all = l.field && hues?.states(frame.fields.find((f) => f.id === l.field));
    const own = l.force ? hues?.force(l.force) : single(all);
    if (hues?.felt && l.parts) l.parts.reduce((px, [text, force]) => px + maths(c, text, px, my, on.size, hues.force(force) ?? ink), mx);
    else {
      const long = maths(c, l.math, mx, my, on.size, own ?? ink);
      if (all && !own) stripes(all).reduce((px, [hue, n]) => { // several kinds in one: a line under it, with as much of each colour as it has of them
        const to = px + (long * n) / all.length;
        polyline(c, [[px, my + 0.42 * on.size], [to, my + 0.42 * on.size]], hue ?? theme.bar, max(1.5, 0.12 * on.size));
        return to;
      }, mx);
    }
    if (!l.words) continue;
    c.font = `${clamp(on.size * 0.74, 8, 13)}px ${SANS}`;
    c.fillStyle = theme.soft;
    if (on.column) c.fillText(fitted(c, l.words, on.right - on.column), on.column, by + 1.1 * on.size);
    else c.fillText(fitted(c, l.words, bw - on.lead - 0.4 * on.size), bx + on.lead + 0.4 * on.size, by + (all && !own ? 2.3 : 2.12) * on.size);
  }
}

export function draw(c, given) {
  const state = { ...given, hues: huesOf(given) };
  const { h, w, room = 0, hues, theme } = state;
  if (hues && keyHigh(state)) drawKey(c, 14, h - room - keyHigh(state), w - 24, hues, theme);
  const { show } = state.params;
  const more = { groups: drawGroups, clumping: drawClumping, galaxy: drawGalaxy }[show];
  if (more) more(c, { ...state, room: under(state) });
  else ({ balance: stage, forces: strengths, lagrangian: equation })[show](c, state);
}
export const chart = (c, state) => strengths(c, { ...state, hues: huesOf(state), keyless: true, hands: false, keep: {} });

// --- what a hand can do ----------------------------------------------------------------------------------------------------------
let gestures = 0;
/** What is done to it shows at once where time stands still. */
const tell = (view, ...what) => { view.act(...what); if (!view.playing) view.act("settle"); };
/** The charge at a height, on the steps that this universe counts in. */
function snapped(charge, grain) {
  return String(Fraction.of(`${round(charge * grain)}/${grain}`));
}
const chipAt = (state, p) => {
  const { at, size } = places(state);
  const hits = state.frame.fields.filter((f) => abs(p.x - at[f.id][0]) <= size.w / 2 + 3 && abs(p.y - at[f.id][1]) <= size.h / 2 + 3);
  return hits.find((f) => f.id === state.frame.picked) ?? hits.at(-1);
};
const pointAt = (state, p) => {
  const on = charted(state);
  const reach = p.touch ? 30 : 18;
  return state.frame.forces.map((f) => ({ name: f.name, by: on.by(f.name), far: hypot(p.x - on.x(state.frame.at), p.y - on.y(min(f.inverse * on.by(f.name), on.high))) })).filter((f) => f.far < reach).sort((a, b) => a.far - b.far)[0];
};
/** Which line of the Lagrangian is under a point: as it was drawn, or before that as `Recorder` measures it, near enough. */
const rough = { font: "", measureText(text) { return { width: 0.5 * parseFloat(/([\d.]+)px/.exec(this.font)[1]) * [...text].length }; }, fillText() {} };
const lineAt = (state, p) => (state.keep?.lines ?? written(rough, state).lines).find((l) => inside(l.box, p));

/** What a finger has hold of at once: a strength on the chart, a particle, or one in the tray. */
const holds = (state, p) => (state.params.show === "forces" ? pointAt(state, p) : state.params.show === "balance" && (chipAt(state, p) || trayed(state).some((it) => inside(it.box, p))));
export const hand = gentle({
  cursor: "default",
  down(p, state, view) {
    const { frame, keep, params } = state;
    if (params.show === "forces") {
      const it = pointAt(state, p);
      if (!it) return false;
      keep.pull = { ...it, gesture: ++gestures };
      return true;
    }
    if (params.show === "lagrangian") {
      const l = lineAt(state, p);
      if (l?.field) tell(view, "pick", l.field === frame.picked ? null : l.field);
      return "loose";
    }
    if (params.show === "clumping") return false;
    if (params.show === "galaxy") { keep.at = distanceAt({ ...state, room: under(state) }, [p.x, p.y]); return "loose"; }
    if (params.show === "groups") {
      const it = groupAt({ ...state, room: under(state) }, p);
      if (it?.add) tell(view, "force", "add", forceFor(frame.group));
      else tell(view, "look", !it || it.name === frame.group ? null : it.name);
      return "loose";
    }
    const on = layout(state);
    const field = chipAt(state, p);
    if (field) {
      const { at, reach } = places(state);
      keep.range = reach;
      keep.held = { id: field.id, from: [p.x, p.y], by: [at[field.id][0] - p.x, at[field.id][1] - p.y], x: p.x, y: p.y, gesture: ++gestures, moved: false, was: field.id === frame.picked };
      tell(view, "pick", field.id);
      return true;
    }
    const k = trayed(state).findIndex((it) => inside(it.box, p));
    if (k >= 0) {
      keep.held = { tray: k, from: [p.x, p.y], x: p.x, y: p.y, moved: false };
      return true;
    }
    const scale = scaled(state).find((it) => inside(it.box, p));
    if (scale) tell(view, "weigh", scale.id === frame.weighed ? null : scale.id);
    else if (frame.axis && p.x < on.map[0] + 170 && p.y > on.map[1] && p.y < on.map[1] + 24) tell(view, "turnTo");
    else tell(view, "pick", null);
    return "loose";
  },
  move(p, state, view) {
    const { frame, keep, params } = state;
    if (params.show === "forces") {
      if (keep.pull) tell(view, "strength", keep.pull.name, round((charted(state).value(p.y) / keep.pull.by) * 10) / 10, keep.pull.gesture);
      return;
    }
    const { held } = keep;
    if (!held) return;
    if (!held.moved && hypot(p.x - held.from[0], p.y - held.from[1]) < 4) return;
    held.moved = true;
    const on = layout(state);
    if (held.tray !== undefined) return void Object.assign(held, { x: p.x, y: p.y });
    Object.assign(held, { x: p.x + held.by[0], y: p.y + held.by[1], out: Boolean(on.tray) && inside(on.tray, p, 4) });
    const { inner: [x0, wide], charge } = places(state);
    if (frame.axis) (keep.x ??= {})[held.id] = (held.x - x0) / max(wide, 1);
    if (!frame.axis || held.out) return;
    const text = snapped(clamp(charge(held.y), -keep.range, keep.range), frame.grain);
    if (text !== held.last) tell(view, "move", held.id, frame.axis, (held.last = text), held.gesture);
  },
  up(p, state, view) {
    const { frame, keep } = state;
    const { held } = keep;
    keep.held = keep.range = keep.pull = null;
    if (!held) return;
    if (held.id) {
      if (held.moved && held.out) tell(view, "drop", held.id);
      else if (!held.moved && held.was) tell(view, "pick", null);
      return;
    }
    const it = frame.tray[held.tray];
    const { map } = layout(state);
    if (held.moved && !inside(map, p)) return;
    const on = places(state);
    const at = held.moved && frame.axis ? snapped(on.charge(p.y), frame.grain) : "0";
    if (frame.axis) { // nothing else moves out of the way
      const share = (px) => (px - on.inner[0]) / max(on.inner[1], 1);
      for (const [id, [px]] of Object.entries(on.at)) (keep.x ??= {})[id] = share(px);
      if (held.moved) keep.dropped = { x: share(p.x), there: frame.order };
    }
    tell(view, "put", it.spec, it.scalar, frame.axis ? { [frame.axis]: at } : {});
  },
  cancel(_, { keep }) {
    keep.held = keep.range = keep.pull = null;
  },
  over(p, state) {
    const { keep, params } = state;
    const was = JSON.stringify([keep.near, keep.over, keep.line, keep.group, keep.at]);
    keep.at = params.show === "galaxy" ? distanceAt({ ...state, room: under(state) }, [p.x, p.y]) : null;
    const group = params.show === "groups" ? groupAt({ ...state, room: under(state) }, p) : null;
    keep.group = group?.add ? "add" : group?.name;
    keep.near = params.show === "balance" ? trayed(state).findIndex((it) => inside(it.box, p)) : -1;
    keep.over = params.show === "forces" ? pointAt(state, p)?.name : undefined;
    const l = params.show === "lagrangian" ? lineAt(state, p) : null;
    keep.line = l?.field ?? l?.force;
    return JSON.stringify([keep.near, keep.over, keep.line, keep.group, keep.at]) !== was;
  },
  leave(_, { keep }) {
    keep.near = -1;
    keep.at = null;
    keep.over = keep.line = keep.group = undefined;
  },
  /** Left and right go from particle to particle, up and down change the charge of the one that is picked, + and − how often it is there, and Delete takes it out. */
  key(key, { frame, params }, view) {
    if (params.show === "forces" || ["clumping", "galaxy"].includes(params.show)) return false;
    if (params.show === "groups") {
      if (/^Arrow/u.test(key)) return tell(view, "look", groupBeside(frame.group ?? "", key)), true;
      if (key === "Escape" && frame.group) return tell(view, "look", null), true;
      if (key === "Enter" && frame.group && forceFor(frame.group)) return tell(view, "force", "add", forceFor(frame.group)), true;
      return false;
    }
    const { fields, picked, axis, grain } = frame;
    const k = fields.findIndex((f) => f.id === picked);
    const field = fields[k];
    if (key === "ArrowLeft" || key === "ArrowRight") {
      if (!fields.length) return false;
      const by = key === "ArrowLeft" ? -1 : 1;
      tell(view, "pick", fields[k < 0 ? (by > 0 ? 0 : fields.length - 1) : (k + by + fields.length) % fields.length].id);
      return true;
    }
    if (key === "Escape" && field) return tell(view, "pick", null), true;
    if (!field) return false;
    if ((key === "ArrowUp" || key === "ArrowDown") && axis) {
      const now = Fraction.of(field.charges[axis].text.replace("−", "-").replace("+", ""));
      tell(view, "move", field.id, axis, String(now.plus(`${key === "ArrowUp" ? 1 : -1}/${grain}`)), 0);
      return true;
    }
    if (key === "+" || key === "=" || key === "-") return tell(view, "alter", field.id, { copies: max(1, field.copies + (key === "-" ? -1 : 1)) }), true;
    if (key === "Delete" || key === "Backspace") return tell(view, "drop", field.id), true;
    return false;
  },
}, { takes: (p, state) => !holds(state, p) });
