import { axes } from "../kit/axes.js";
import { SANS, pixels, polyline, disc } from "../kit/draw.js";
import { css } from "../kit/colour.js";
import { Globe } from "../kit/globe.js";
import { paint } from "./phase-space.js";
import { DT, DY, EDGE, WINDOW, resolution } from "./probes.js";

// Linear RGB, shared between both Wigner plots and the sign key.
const hues = [[1, 0.085, 0.065], [0.04, 0.27, 1]];
const ticks = (values) => values.map((v) => [v, String(+v.toFixed(2))]);
function optical(c, theme, values, cx, cy, size, zoom, keep) {
  const left = cx - size / 2,
    top = cy - size / 2;
  const centre = 10 * WINDOW,
    half = Math.round(10 * zoom),
    n = half * 2 + 1;
  zoom = half / 10;
  pixels(c, {
    width: n,
    height: n,
    at: [left, top, size, size],
    keep,
    fill(data) {
      for (let j = 0; j < n; j++)
        for (let i = 0; i < n; i++) {
          const v = values[(centre - half + i) * (2 * centre + 1) + centre + half - j];
          const hue = hues[v < 0 ? 1 : 0],
            gain = 1 - Math.exp(-3 * Math.abs(v));
          const k = (i + j * n) * 4;
          for (let a = 0; a < 3; a++) {
            const q = theme.ground[a] * (1 - gain) + hue[a] * gain;
            data[k + a] = 255 * (q < 0.00313 ? 12.92 * q : 1.055 * q ** (1 / 2.4) - 0.055);
          }
          data[k + 3] = 255;
        }
    },
  });
  const marks = ticks([-zoom, 0, zoom]);
  axes(c, theme, [left, top, size, size], {
    bottom: { at: (x) => cx + (x * size) / (2 * zoom), ticks: marks },
    left: { at: (y) => cy - (y * size) / (2 * zoom), ticks: marks },
  });
  polyline(
    c,
    [
      [left, cy],
      [left + size, cy],
    ],
    theme.veil(0.24),
    1,
  );
  polyline(
    c,
    [
      [cx, top],
      [cx, top + size],
    ],
    theme.veil(0.24),
    1,
  );
}
function trace(c, theme, box, lo, hi, bottom, lines, marker) {
  const [x, y, w, h] = box;
  const X = (t) => x + (w * (t - bottom[0])) / (bottom.at(-1) - bottom[0]);
  const Y = (v) => y + (h * (hi - v)) / (hi - lo);
  axes(c, theme, box, { left: { at: Y, ticks: ticks(lo ? [lo, 0, hi] : [0, hi]) }, bottom: { at: X, ticks: ticks(bottom) } });
  if (lo < 0)
    polyline(
      c,
      [
        [x, Y(0)],
        [x + w, Y(0)],
      ],
      theme.rule,
      1,
    );
  for (const [points, dashed] of lines) {
    const colour = css(hues[dashed ? 0 : 1], theme.light ? 0.58 : 1);
    const path = points.map(([t, v]) => [X(t), Y(v)]);
    if (path.length > 1) polyline(c, path, colour, dashed ? 2 : 2.3, dashed ? [5, 4] : []);
    if (path.length === 1) disc(c, ...path[0], 3, colour);
  }
  if (marker != null)
    polyline(
      c,
      [
        [X(marker), y],
        [X(marker), y + h],
      ],
      theme.soft,
      2,
      [4, 3],
    );
}

export function drawProbes(c, { frame: f, params: p, theme, angle, w, h, room, head = 0, keep }) {
  const continuous = p.runMode === "continuous",
    record = f.record,
    n = record.length;
  const compare = !continuous && p.view === "compare";
  const stage = continuous ? 0 : p.view === "before" ? 0 : p.view === "after" && n ? 2 : 1;
  c.save();
  if (head) head += 12;
  c.translate(0, head);
  const bottom = h - head - room - 7,
    split = bottom * (compare ? 0.72 : 0.66);
  const size = Math.max(40, Math.min(w * 0.38, split - 58));
  const cx = w * 0.245,
    cy = split / 2 + 3;
  const font = Math.max(12, Math.min(18, w / 29, bottom / 19));
  function label(s, x, y, colour = theme.ink) {
    c.fillStyle = colour;
    c.textBaseline = "alphabetic";
    c.textAlign = "center";
    c.font = font + "px " + SANS;
    c.fillText(s, x, y);
  }
  function sphere(index, x, y, diameter) {
    const ball = new Globe(angle, [x, y], diameter / 2);
    const map = f.maps[index];
    const cache = (keep[index] ??= {});
    if (cache.last !== map) {
      cache.last = map;
      cache.serial = (cache.serial ?? 0) + 1;
    }
    paint(ball, c, { map, ...resolution(p.count), hues, theme, keep: (cache.skin ??= {}), key: cache.serial, gain: 1.8 });
    ball.circles(c, theme);
    ball.letters(
      c,
      theme,
      [
        ["x", [1, 0, 0]],
        ["y", [0, 1, 0]],
        ["z", [0, 0, 1], 1.08],
      ],
      font,
    );
  }
  const titles = ["Before", "Coupled", "Measured"];
  const signs = (x, y) => {
    label("+ W", x - 24, y, css(hues[0], theme.light ? 0.42 : 1));
    label("− W", x + 24, y, css(hues[1], theme.light ? 0.42 : 1));
  };
  function plane(index, x, y, diameter) {
    optical(c, theme, index ? f.output : f.input, x, y, diameter, p.zoom, (keep["plane" + index] ??= {}));
    label("x", x + diameter / 2 + 10, y + 4);
    label("y", x - diameter / 2 + 8, y - diameter / 2 + font + 1);
  }
  const right = w * 0.76;
  if (compare) {
    // Keep each pulse stage in one column. The detector replaces the last
    // optical map with the actual readings. All spheres share one camera.
    const columns = n ? 3 : 2;
    const width = w / columns;
    const mid = (split + font) / 2;
    const diameter = Math.max(24, Math.min(width - 35, mid - font - 1.9 * font, split - mid - 22));
    for (let i = 0; i < columns; i++) {
      const x = width * (i + 0.5);
      const value = width > 208 ? " · ⟨Jz⟩ " + f.means[i].toFixed(2) : "";
      label(titles[i] + value, x, font);
      sphere(i, x, (font + mid) / 2, diameter);
      const y = (mid + split - 15) / 2;
      if (i < 2) {
        // Leave space for the full negative tick (e.g. −11.5) on narrow screens.
        const extra = Math.max(0, c.measureText(String(-p.zoom)).width + 7 - (width - diameter) / 2 - 4);
        plane(i, x + 4 + extra / 2, y, diameter - extra);
      } else {
        const bound = 1.1 * record.reduce((m, v) => Math.max(m, Math.abs(v)), 1);
        const left = width * 2 + 35;
        const end = Math.max(2, n);
        label("y · pulse", x + 6, mid + font);
        trace(
          c,
          theme,
          [left, mid + font + 6, w - left - 13, Math.max(10, split - mid - font - 25)],
          -bound,
          bound,
          [1, end],
          [[record.map((v, j) => [j + 1, v])]],
        );
      }
    }
    signs(width, mid + 1);
  } else {
    sphere(stage, cx, cy, size);
    const value = continuous ? f.mean : f.means[stage];
    label((continuous ? "Atoms" : p.view === "after" && !n ? "Await y" : titles[stage]) + " · ⟨Jz⟩ " + value.toFixed(2), cx, font + 1);
    signs(cx, split - 1);
    c.font = font - 1 + "px " + SANS;
    if (!continuous && stage !== 2) {
      plane(stage, right, cy, size);
      label("Light · W(x, y)", right, font + 1);
    } else {
      const points = continuous ? record.map((r, i) => [(i + 1) * DT, r.mean]) : record.map((v, i) => [i + 1, v]);
      const estimate = continuous ? record.flatMap((r, i) => (r.estimate == null ? [] : [[(i + 1) * DT, r.estimate]])) : [];
      const max = 1.1 * points.concat(estimate).reduce((m, [, v]) => Math.max(m, Math.abs(v)), continuous ? p.count / 2 : 1);
      const end = Math.max(continuous ? 1 : 2, continuous ? n * DT : n);
      label(continuous ? (p.kappa * p.efficiency ? "⟨Jz⟩  /  fit – –" : "⟨Jz⟩ · no signal") : "y · light discarded", right, font + 1);
      trace(c, theme, [w * 0.53 + 28, 32, w * 0.44 - 28, Math.max(12, split - 72)], -max, max, [0, end], [[estimate, true], [points]]);
      label(continuous ? "time" : "pulse", right, split - 3, theme.soft);
    }
  }
  const box = [49, split + font + 10, w - 69, Math.max(8, bottom - split - font - 32)];
  if (continuous) {
    const max = Math.ceil(Math.max(5, ...record.map((r) => Math.abs(r.current))));
    const end = Math.max(1, n * DT);
    label("Photocurrent ΔY/Δt  ·  time", w / 2, split + font + 2);
    trace(c, theme, box, -max, max, [0, end / 2, end], [[record.map((r, i) => [(i + 1) * DT, r.current])]]);
  } else {
    const marker = record.at(-1);
    const edge = Math.max(
      6,
      Math.ceil(Math.abs(marker ?? 0)),
      Math.ceil(Math.max(...f.density.map((v, i) => (v > 1e-5 ? Math.abs(i * DY - EDGE) : 0)))),
    );
    const points = f.density.map((v, i) => [(i - EDGE / DY) * DY, v]).filter(([y]) => Math.abs(y) <= edge);
    label("p(y)  ·  phase quadrature y" + (n ? "   /   last " + marker.toFixed(2) : ""), w / 2, split + font + 2);
    trace(c, theme, box, 0, Math.max(...f.density) * 1.07, [-edge, -edge / 2, 0, edge / 2, edge], [[points]], marker);
  }
  c.restore();
}
