// Settings that glide to a new value while a simulation runs, and a chart of the last seconds. Several labs that break a law and mend it share them.

import { SANS, polyline } from "../kit/draw.js";

const { max, min } = Math;
export const RAMP = 0.8; // seconds
const smooth = (v) => (v <= 0 ? 0 : v >= 1 ? 1 : v * v * (3 - 2 * v));

/** Numbers by name, each on its way from what it was to what it should be. */
export class Glide {
  constructor(values) {
    this.to = { ...values };
    this.from = { ...values };
    this.since = Object.fromEntries(Object.keys(values).map((name) => [name, -Infinity]));
    this.changed = -Infinity;
  }
  /** What each number is at a time. */
  at(t) {
    const out = {};
    for (const name in this.to) out[name] = this.from[name] + (this.to[name] - this.from[name]) * smooth((t - this.since[name]) / RAMP);
    return out;
  }
  /** How fast each changes. */
  rate(t) {
    const out = {};
    for (const name in this.to) {
      const u = (t - this.since[name]) / RAMP;
      out[name] = u > 0 && u < 1 ? ((this.to[name] - this.from[name]) * 6 * u * (1 - u)) / RAMP : 0;
    }
    return out;
  }
  /** New targets, at once if `fresh`. Says whether there was anything new. */
  set(values, t, fresh = false) {
    const now = this.at(t);
    let any = false;
    for (const name in values) {
      if (values[name] === this.to[name]) continue;
      [this.from[name], this.to[name], this.since[name]] = [fresh ? values[name] : now[name], values[name], fresh ? -Infinity : t];
      any = true;
    }
    if (any) this.changed = fresh ? -Infinity : t;
    return any;
  }
}

/** Keeps `{ is, at }` for something that can change: since when it has been what it is. */
export const since = (was, is, when) => (was?.is === is ? was : { is, at: when });

/** Lines from rows of numbers, [time, value, value, ...], where a time that is no number starts a new line. */
export function linesOf(rows, width, column, from) {
  const out = [[]];
  for (let i = 0; i < rows.length; i += width) {
    if (Number.isNaN(rows[i])) out.push([]);
    else if (rows[i] >= from) out.at(-1).push([rows[i], rows[i + column]]);
  }
  return out;
}

/**
 * The last `past` seconds: `lines`, each with its `parts` (lists of [time, value]), `colour`, `name` and perhaps `width` and `dash`; `least`, the smallest range to show; `floor`, where
 * the range begins, if it should; `clip`, the values that it goes no further than; `changed`, when a setting began to change, shown as a band.
 */
export function chart(c, [x, y, w, h], theme, { title, t, past = 14, lines, least = 1, floor = null, clip = null, changed = -Infinity }) {
  const held = (v) => (clip ? min(max(v, clip[0]), clip[1]) : v);
  let [lo, hi] = [Infinity, -Infinity];
  for (const { parts } of lines) for (const part of parts) for (const [, v] of part) [lo, hi] = [min(lo, held(v)), max(hi, held(v))];
  if (!(hi >= lo)) [lo, hi] = [0, 0];
  if (floor !== null) lo = floor;
  const span = max(hi - lo, least) * 1.2;
  const mid = floor === null ? (lo + hi) / 2 : floor + 0.42 * span;
  const small = w < 190;
  const [top, tall] = [y + 22, h - 44];
  c.textAlign = "left";
  c.textBaseline = "alphabetic";
  c.font = `${small ? 11 : 13}px ${SANS}`;
  c.fillStyle = theme.ink;
  c.fillText(title, x, y + 11);
  if (tall < 16) return;
  const px = (when) => x + ((when - t + past) / past) * (w - 6);
  const py = (v) => top + tall * (0.5 - (held(v) - mid) / span);
  if (changed > t - past) {
    const a = px(changed);
    c.fillStyle = theme.veil(0.12);
    c.fillRect(a, top, max(px(min(t, changed + RAMP)) - a, 1), tall);
  }
  polyline(c, [[x, top + tall], [x + w, top + tall]], theme.rule, 1);
  if (floor === null && mid - span / 2 < 0 && mid + span / 2 > 0) polyline(c, [[x, py(0)], [x + w, py(0)]], theme.line, 1);
  for (const { parts, colour, width = 2.5, dash = [] } of lines) for (const part of parts) if (part.length > 1) polyline(c, part.map(([when, v]) => [px(when), py(v)]), colour, width, dash);
  const low = y + h - 6;
  const named = lines.filter((it) => it.name);
  const size = small ? 10 : 12;
  c.font = `${size}px ${SANS}`;
  let at = x;
  const wide = named.map(({ name }) => 22 + 0.56 * size * name.length + 10);
  const by = min(1, w / wide.reduce((a, b) => a + b, 0));
  c.font = `${max(8, size * by)}px ${SANS}`;
  named.forEach(({ name, colour, width = 2.5, dash = [] }, i) => {
    polyline(c, [[at, low - 4], [at + 17 * by, low - 4]], colour, width, dash);
    c.fillStyle = theme.soft;
    c.fillText(name, at + 22 * by, low);
    at += wide[i] * by;
  });
}

export function arrow(c, x, y, dx, dy, colour, width = 1.5) {
  const long = Math.hypot(dx, dy);
  if (long < 1.5) return;
  const [u, v] = [dx / long, dy / long];
  const head = min(0.45 * long, 5 + width);
  polyline(c, [[x, y], [x + dx - 0.6 * head * u, y + dy - 0.6 * head * v]], colour, width);
  c.beginPath();
  c.moveTo(x + dx, y + dy);
  c.lineTo(x + dx - head * u + 0.5 * head * v, y + dy - head * v - 0.5 * head * u);
  c.lineTo(x + dx - head * u - 0.5 * head * v, y + dy - head * v + 0.5 * head * u);
  c.closePath();
  c.fillStyle = colour;
  c.fill();
}
export const words = (c, text, x, y, colour, size = 13, align = "left") => {
  c.font = `${size}px ${SANS}`;
  c.textAlign = align;
  c.textBaseline = "alphabetic";
  c.fillStyle = colour;
  c.fillText(text, x, y);
};
