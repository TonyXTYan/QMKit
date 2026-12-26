// The ball of one spin, small enough for nine on a board: an arrow in three dimensions, with a look of its own for each of the six ways
// along the axes, and their names in kets where they are asked for.

import { css, phaseColour } from "../kit/colour.js";
import { SERIF, disc, polyline } from "../kit/draw.js";
import { Globe } from "../kit/globe.js";

const { PI, cos, hypot, max, sin } = Math;
/** Seen so that x comes towards you and y goes to the right. So +x is short and near, −x short and far, and ±y long, one to each side. */
export const VIEW = { yaw: 2.04, pitch: 0.5 };
/** `[axis, sign]`, with axis 1, 2 or 3 for x, y or z, as a point of the ball. */
export const vector = ([axis, sign]) => [1, 2, 3].map((k) => (k === axis ? sign : 0));
export const SIX = [1, 2, 3].flatMap((axis) => [[axis, 1], [axis, -1]]);
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
/** Hue is the phase, which is the angle round the equator. Up and down have none. */
const tint = (theme, v) => (hypot(v[0], v[1]) < 0.02 ? theme.strong : css(phaseColour(v[0], v[1])));

/** The state of a spin along `[axis, sign]`, as a ket with its middle at (x, y): an arrow up for +1 and down for −1, and its axis below.
 *  All but the letter is drawn as lines, for few fonts have the arrows. */
export function ket(c, x, y, [axis, sign], size, style) {
  const at = (u, v) => [x + u * size, y - v * size];
  const line = max(1, 0.075 * size);
  polyline(c, [at(-0.68, 0.52), at(-0.68, -0.52)], style, line);
  polyline(c, [at(-0.36, -0.42 * sign), at(-0.36, 0.42 * sign)], style, 1.15 * line);
  polyline(c, [at(-0.56, 0.16 * sign), at(-0.36, 0.44 * sign), at(-0.16, 0.16 * sign)], style, 1.15 * line);
  polyline(c, [at(0.48, 0.52), at(0.68, 0), at(0.48, -0.52)], style, line);
  c.font = `italic ${(0.78 * size).toFixed(1)}px ${SERIF}`;
  c.textAlign = "center";
  c.textBaseline = "alphabetic";
  c.fillStyle = style;
  c.fillText("xyz"[axis - 1], ...at(0.14, -0.52));
}

/** The outline round some points. */
function hull(points) {
  const sorted = [...points].sort((p, q) => p[0] - q[0] || p[1] - q[1]);
  const half = (list) => {
    const out = [];
    for (const p of list) {
      while (out.length > 1 && (out.at(-1)[0] - out.at(-2)[0]) * (p[1] - out.at(-2)[1]) <= (out.at(-1)[1] - out.at(-2)[1]) * (p[0] - out.at(-2)[0])) out.pop();
      out.push(p);
    }
    return out.slice(0, -1);
  };
  return [...half(sorted), ...half(sorted.reverse())];
}
function area(c, points, fill, edge = null, width = 1, dash = []) {
  c.beginPath();
  points.forEach((p, i) => (i ? c.lineTo(...p) : c.moveTo(...p)));
  c.closePath();
  if (fill) {
    c.fillStyle = fill;
    c.fill();
  }
  if (!edge) return;
  c.strokeStyle = edge;
  c.lineWidth = width;
  c.setLineDash(dash);
  c.stroke();
  c.setLineDash([]);
}

export class SpinBall extends Globe {
  constructor(at, radius) {
    super(VIEW, at, radius);
  }
  /** Where a word belongs that is `far` radii from the middle, the way that `v` goes on the picture. */
  beside(v, far) {
    const [x, y] = this.put(v);
    const d = hypot(x - this.x, y - this.y);
    return [this.x + ((x - this.x) * far * this.radius) / d, this.y + ((y - this.y) * far * this.radius) / d];
  }
  /** The ball, its level circle and the three axes. The four ends of the level ones have the colour that an arrow there has. */
  glass(c, theme, { filled = false, line = 1 } = {}) {
    const { x, y, radius } = this;
    disc(c, x, y, radius, filled ? theme.veil(0.16) : null, theme.veil(filled ? 0.6 : 0.4), line);
    const level = Array.from({ length: 49 }, (_, i) => this.put([cos((i * PI) / 24), sin((i * PI) / 24), 0]));
    area(c, level.slice(0, -1), theme.veil(0.06));
    this.circle(c, theme, (a) => [cos(a), sin(a), 0], [0.4, 0.2]);
    if (filled) return;
    for (const v of [[1, 0, 0], [0, 1, 0], [0, 0, 1]]) polyline(c, [this.put(v.map((q) => -q)), this.put(v)], theme.veil(0.2), line);
    const was = c.globalAlpha;
    c.globalAlpha = 0.75 * was;
    for (const it of SIX.slice(0, 4)) disc(c, ...this.put(vector(it)), max(1.4, 0.05 * radius), tint(theme, vector(it)), tint(theme, vector(it)), 0);
    c.globalAlpha = was;
  }
  /** An arrow in three dimensions: thick and with its point to you when it comes near, thin and with its back to you when it goes away. */
  spear(c, theme, v, { strength = 1, hollow = false } = {}) {
    const { back, radius } = this;
    const size = hypot(...v);
    const u = v.map((q) => q / size);
    const near = dot(u, back);
    const [long, wide] = [0.42, 0.155];
    const e = cross(u, Math.abs(u[2]) < 0.9 ? [0, 0, 1] : [1, 0, 0]);
    const e1 = e.map((q) => q / hypot(...e));
    const e2 = cross(u, e1);
    const neck = v.map((q, k) => q - long * u[k]);
    const swell = 1 + 0.22 * near;
    const ring = Array.from({ length: 24 }, (_, i) => this.put(neck.map((q, k) => q + wide * swell * (e1[k] * cos((i * PI) / 12) + e2[k] * sin((i * PI) / 12)))));
    const colour = tint(theme, v);
    const was = c.globalAlpha;
    c.globalAlpha = was * strength;
    const [ax, ay] = [this.x, this.y];
    const [bx, by] = this.put(neck);
    const far = hypot(bx - ax, by - ay) || 1;
    const [nx, ny] = [-(by - ay) / far, (bx - ax) / far];
    const [w0, w1] = [0.035 * radius, 0.05 * swell * radius].map((w) => max(w, 0.7));
    const shaft = [[ax - nx * w0, ay - ny * w0], [bx - nx * w1, by - ny * w1], [bx + nx * w1, by + ny * w1], [ax + nx * w0, ay + ny * w0]];
    const line = max(1, 0.03 * radius);
    const parts = [
      () => (hollow ? polyline(c, [[ax, ay], [bx, by]], colour, 1.6 * line, [3, 3]) : area(c, shaft, colour)),
      () => area(c, hull([...ring, this.put(v)]), hollow ? theme.paper : colour, hollow ? colour : theme.paper, hollow ? 1.3 * line : 0.7 * line),
      () => near < -0.05 && area(c, ring, hollow ? theme.paper : colour, hollow ? colour : theme.paper, line),
    ];
    if (near < -0.05) parts.push(parts.shift()); // it goes away, so its shaft is in front of its head
    if (strength < 1) parts.unshift(() => {
      c.globalAlpha = was;
      area(c, hull([...ring, this.put(v)]), theme.paper);
      c.globalAlpha = was * strength;
    });
    for (const part of parts) part();
    c.globalAlpha = was;
  }
  /** The kets of some directions, beside the ends of their arrows. `lit` is the one that the arrow has, if it has one. */
  names(c, theme, list, size, lit = null) {
    for (const it of list) {
      const own = lit && String(lit) === String(it);
      const [x, y] = this.beside(vector(it), it[0] === 3 ? 1.4 : it[0] === 2 ? 1 + (1.02 * size) / this.radius : 1 + (0.9 * size) / this.radius);
      const aside = it[0] === 3 ? 0.2 * this.radius + size : 0; // the marks of up and down have that place
      ket(c, x + aside, y, it, size, own ? theme.strong : theme.soft);
    }
  }
}
