// Words, numbers and frames for the plots of the measurement lab, from the outlines of LaTeX's letters in meter-labels.js: full boxes with large and small ticks.

import { formulae, outlines } from "./meter-labels.js";
import { polylines } from "../kit/draw.js";

const EM = 640; // of the outlines
/** `what` is the name of a formula, a number, or a list of both. */
const partsOf = (what) => (Array.isArray(what) ? what.flatMap(partsOf) : typeof what === "string" && formulae[what] ? [formulae[what]] : [...String(what).replace("−", "-")].map((ch) => formulae[ch]));
export const wide = (what, size) => (partsOf(what).reduce((sum, [w]) => sum + w, 0) * size) / EM;

/** Writes it with its baseline at y. `align` is 0 for a start at x, 0.5 for the middle and 1 for the end. Gives the place where it ends. */
export function math(c, what, x, y, size, colour, align = 0) {
  const parts = partsOf(what);
  const scale = size / EM;
  const long = parts.reduce((sum, [w]) => sum + w, 0);
  c.save();
  c.translate(x - long * scale * align, y);
  c.scale(scale, scale);
  c.fillStyle = colour;
  c.beginPath();
  const bars = [];
  let from = 0;
  for (const [w, letters, ...lines] of parts) {
    for (const [k, left, down] of letters) {
      const path = outlines[k];
      const a = left + from;
      for (let j = 0; j < path.length;) {
        const op = path[j++];
        if (op === "Z") c.closePath();
        else if (op === "M") c.moveTo(a + path[j++], down + path[j++]);
        else if (op === "L") c.lineTo(a + path[j++], down + path[j++]);
        else c.bezierCurveTo(a + path[j++], down + path[j++], a + path[j++], down + path[j++], a + path[j++], down + path[j++]);
      }
    }
    for (const bar of lines) bars.push([bar[0] + from, bar[1], bar[2], bar[3]]);
    from += w;
  }
  c.fill();
  for (const bar of bars) c.fillRect(...bar);
  c.restore();
  return x + long * scale * (1 - align);
}

/** Round numbers from a to b, at most `most` steps of 1, 2 or 5 times a power of ten apart, and what parts such a step into small ticks. */
export function ticks(a, b, most, whole = false) {
  const rough = (b - a) / Math.max(most, 1);
  const p = 10 ** Math.floor(Math.log10(rough));
  const steps = [1, 2, 5, 10].map((m) => m * p);
  const count = (s) => Math.floor(b / s + 1e-9) - Math.ceil(a / s - 1e-9) + 1;
  let at = steps.findIndex((s) => s >= rough * (1 - 1e-9));
  while (at > 0 && count(steps[at]) < Math.min(most, 3)) at--;
  let step = steps[at];
  if (whole) step = Math.max(1, Math.round(step));
  const out = [];
  for (let i = Math.ceil(a / step - 1e-9); i * step <= b + 1e-9 * step; i++) out.push(i * step);
  const lead = Math.round(step / 10 ** Math.floor(Math.log10(step) + 1e-9));
  const small = whole && step < 5 ? step : step / (lead === 2 ? 4 : 5);
  const minor = [];
  for (let i = Math.ceil(a / small - 1e-9); i * small <= b + 1e-9 * small; i++) minor.push(i * small);
  return { step, major: out, minor };
}
const written = (v, step) => (Math.abs(v) < 1e-12 ? "0" : v.toFixed(Math.max(0, -Math.floor(Math.log10(step) + 1e-9))));

/**
 * A box at [x, y, w, h] with ticks on all four sides. `bottom` and `left` are { from, to, name, ticks, whole, bare }: numbers and a name go outside, unless `bare`.
 * The numbers at either end of an axis stay within the box's own width, so that nothing is cut off at the edge of the picture.
 */
export function frame(c, theme, [x, y, w, h], { bottom, left, size = 13 }) {
  const [large, small] = [[], []];
  const D = size * 0.45;
  if (bottom) {
    const { from, to } = bottom;
    const t = bottom.ticks ?? ticks(from, to, Math.max(2, Math.floor(w / (4.4 * size))), bottom.whole);
    const at = (v) => x + (w * (v - from)) / (to - from || 1);
    for (const v of t.minor) small.push([[at(v), y + h], [at(v), y + h - D * 0.55]], [[at(v), y], [at(v), y + D * 0.55]]);
    let last = -Infinity;
    for (const v of t.major) {
      large.push([[at(v), y + h], [at(v), y + h - D]], [[at(v), y], [at(v), y + D]]);
      if (bottom.bare) continue;
      const words = t.words?.(v) ?? written(v, t.step);
      const long = wide(words, size);
      const start = Math.min(Math.max(at(v) - long / 2, x - 0.6 * size), x + w + 0.6 * size - long);
      if (start < last + 0.6 * size) continue;
      math(c, words, start, y + h + 1.15 * size, size, theme.ink);
      last = start + long;
    }
    if (bottom.name) math(c, bottom.name, x + w / 2, y + h + 2.45 * size, size * 1.08, theme.ink, 0.5);
  }
  if (left) {
    const { from, to } = left;
    const t = left.ticks ?? ticks(from, to, Math.max(2, Math.floor(h / (2.6 * size))), left.whole);
    const at = (v) => y + h - (h * (v - from)) / (to - from || 1);
    for (const v of t.minor) small.push([[x, at(v)], [x + D * 0.55, at(v)]], [[x + w, at(v)], [x + w - D * 0.55, at(v)]]);
    let long = 0;
    for (const v of t.major) {
      large.push([[x, at(v)], [x + D, at(v)]], [[x + w, at(v)], [x + w - D, at(v)]]);
      if (left.bare) continue;
      const words = written(v, t.step);
      long = Math.max(long, wide(words, size));
      math(c, words, x - 0.45 * size, Math.min(Math.max(at(v) + 0.33 * size, y + 0.62 * size), y + h + 0.1 * size), size, theme.ink, 1);
    }
    if (left.name) {
      c.save();
      c.translate(x - long - 1.05 * size, y + h / 2);
      c.rotate(-Math.PI / 2);
      math(c, left.name, 0, 0, size * 1.08, theme.ink, 0.5);
      c.restore();
    }
  }
  polylines(c, small, theme.soft, 1);
  polylines(c, large, theme.ink, 1.3);
  c.strokeStyle = theme.ink;
  c.lineWidth = 1.7;
  c.strokeRect(x, y, w, h);
}
