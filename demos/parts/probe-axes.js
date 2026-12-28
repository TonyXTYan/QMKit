// LaTeX outlines use the same canvas paths in a browser, a worker and a still.
import { outlines, formulae } from "./probe-labels.js";
import { polylines } from "../kit/draw.js";

export function math(c, key, x, y, size, colour, align = 0.5) {
  const parts = formulae[key] ? [formulae[key]] : [...String(key)].map((ch) => formulae[ch]);
  const width = parts.reduce((s, part) => s + part[0], 0);
  const scale = size / 640;
  c.save();
  c.translate(x - width * scale * align, y);
  c.scale(scale, scale);
  c.fillStyle = colour;
  let offset = 0;
  for (const [advance, glyphs, rule] of parts) {
    for (const [k, left, top] of glyphs) {
      const path = outlines[k];
      const a = left + offset;
      c.beginPath();
      for (let j = 0; j < path.length;) {
        const op = path[j++];
        if (op === "Z") c.closePath();
        else if (op === "M") c.moveTo(a + path[j++], top + path[j++]);
        else if (op === "L") c.lineTo(a + path[j++], top + path[j++]);
        else c.bezierCurveTo(a + path[j++], top + path[j++], a + path[j++], top + path[j++], a + path[j++], top + path[j++]);
      }
      c.fill();
    }
    if (rule) c.fillRect(...rule);
    offset += advance;
  }
  c.restore();
}

const number = (v) => String(+v.toFixed(Math.abs(v) < 0.01 ? 4 : 2));
export function frameAxes(c, theme, box, horizontal, vertical, size) {
  const [x, y, w, h] = box;
  c.strokeStyle = theme.soft;
  c.lineWidth = 1.6;
  c.strokeRect(x, y, w, h);
  const major = [], minor = [];
  for (const [across, values] of [[true, horizontal], [false, vertical]]) {
    const lo = values[0], hi = values.at(-1);
    const place = (v) => {
      const t = hi === lo ? 0.5 : (v - lo) / (hi - lo);
      return across ? x + w * t : y + h * (1 - t);
    };
    const tick = (at, big) => {
      const lines = big ? major : minor;
      const d = big ? 5 : 2.6;
      if (across) lines.push([[at, y], [at, y + d]], [[at, y + h], [at, y + h - d]]);
      else lines.push([[x, at], [x + d, at]], [[x + w, at], [x + w - d, at]]);
    };
    values.forEach((value, i) => {
      const at = place(value);
      if (i) {
        const last = place(values[i - 1]);
        for (let j = 1; j < 5; j++) tick(last + (at - last) * j / 5, false);
      }
      tick(at, true);
      if (i && i < values.length - 1 && (across ? w < 48 * (values.length - 1) : h < 38)) return;
      if (across) math(c, number(value), at, y + h + size, size, theme.ink);
      else math(c, number(value), x - 5, Math.max(at + size * 0.32, y + size * 0.63), size, theme.ink, 1);
    });
  }
  polylines(c, minor, theme.soft, 0.9);
  polylines(c, major, theme.ink, 1.4);
}

// A lone sample sits on its only labelled tick. Empty plots have no time ticks.
export function times(n, dt) {
  if (!n) return [];
  if (n === 1) return [dt];
  return n > 4 ? [dt, Math.ceil(n / 2) * dt, n * dt] : [dt, n * dt];
}
export function extent(values, pad) {
  const a = Math.min(...values), b = Math.max(...values);
  if (!values.length) return [-pad, pad];
  const gap = Math.max(pad, (b - a) * 0.08);
  const unit = 10 ** Math.floor(Math.log10((b - a + 2 * gap) / 4));
  return [Math.floor((a - gap) / unit) * unit, Math.ceil((b + gap) / unit) * unit];
}
