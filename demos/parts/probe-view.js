import { frameAxes, math, times, extent } from "./probe-axes.js";
import { SERIF, pixels, polyline, disc } from "../kit/draw.js";
import { css } from "../kit/colour.js";
import { Globe } from "../kit/globe.js";
import { paint } from "./phase-space.js";
import { DT, DY, EDGE, WINDOW, resolution } from "./probes.js";

// Linear RGB, shared between both Wigner plots and the sign key.
const hues = [[1, 0.085, 0.065], [0.04, 0.27, 1]];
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
  const marks = [-zoom, 0, zoom];
  frameAxes(c, theme, [left, top, size, size], marks, marks, size < 140 ? 12 : 15);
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
function trace(c, theme, box, lo, hi, bottom, lines, marker, bars) {
  const [x, y, w, h] = box;
  const X = (t) => bottom.length < 2 ? x + w / 2 : x + (w * (t - bottom[0])) / (bottom.at(-1) - bottom[0]);
  const Y = (v) => y + (h * (hi - v)) / (hi - lo);
  const mid = lo < 0 && hi > 0 && Math.min(-lo, hi) > 0.23 * (hi - lo) ? 0 : (lo + hi) / 2;
  frameAxes(c, theme, box, bottom, [lo, mid, hi], w < 180 ? 12 : 15);
  if (bars) {
    const width = w / bars.length;
    c.fillStyle = css(hues[1], theme.light ? 0.58 : 1);
    bars.forEach((v, i) => {
      if (v) c.fillRect(x + i * width, Y(v), Math.max(1, width - 0.6), Y(0) - Y(v));
    });
  }
  if (lo < 0 && hi > 0)
    polyline(
      c,
      [
        [x, Y(0)],
        [x + w, Y(0)],
      ],
      theme.rule,
      1,
    );
  for (const [points, dashed, fine] of lines) {
    c.save();
    if (fine) c.globalAlpha = 0.62;
    const colour = fine ? theme.soft : css(hues[dashed ? 0 : 1], theme.light ? 0.58 : 1);
    const path = points.map(([t, v]) => [X(t), Y(v)]);
    if (path.length > 1) polyline(c, path, colour, fine ? 1 : dashed ? 2 : 2.6, dashed ? [5, 4] : []);
    if (path.length === 1) disc(c, ...path[0], 3, colour);
    c.restore();
  }
  if (marker != null)
    polyline(
      c,
      [
        [X(marker), y],
        [X(marker), y + h],
      ],
      css(hues[0], theme.light ? 0.58 : 1),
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
    split = bottom * (continuous ? 0.56 : compare ? 0.7 : 0.64);
  const size = Math.max(40, Math.min(w * 0.38, split - 58));
  const cx = w * 0.245,
    cy = split / 2 + 3;
  const font = Math.max(12, Math.min(18, w / 29, bottom / 19));
  function label(s, x, y, colour = theme.ink) {
    c.fillStyle = colour;
    c.textBaseline = "alphabetic";
    c.textAlign = "center";
    c.font = font + "px " + SERIF;
    c.fillText(s, x, y);
  }
  const tex = (key, x, y, colour = theme.ink, align) => math(c, key, x, y, font + 1, colour, align);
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
  function caption(title, value, x, space) {
    c.font = font + "px " + SERIF;
    const digits = value.toFixed(2);
    const text = title + "  ";
    const width = c.measureText(text).width;
    const span = width + (2.1 + 0.52 * digits.length) * font;
    if (span > space - 6) return label(title, x, font);
    const left = x - span / 2;
    label(text, left + width / 2, font);
    math(c, "spin", left + width, font, font, theme.ink, 0);
    math(c, digits, left + width + 2.1 * font, font, font, theme.ink, 0);
  }
  const signs = (x, y) => {
    tex("plus", x - 24, y, css(hues[0], theme.light ? 0.42 : 1));
    tex("minus", x + 24, y, css(hues[1], theme.light ? 0.42 : 1));
  };
  function plane(index, x, y, diameter) {
    optical(c, theme, index ? f.output : f.input, x, y, diameter, p.zoom, (keep["plane" + index] ??= {}));
    tex("x", x + diameter / 2 + 10, y + 4);
    tex("y", x - diameter / 2 + 8, y - diameter / 2 + font + 1);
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
      caption(titles[i], f.means[i], x, width);
      sphere(i, x, (font + mid) / 2, diameter);
      const y = (mid + split - 15) / 2;
      if (i < 2) {
        // Leave space for the full negative tick (e.g. −11.5) on narrow screens.
        const extra = Math.max(0, c.measureText(String(-p.zoom)).width + 7 - (width - diameter) / 2 - 4);
        plane(i, x + 4 + extra / 2, y, diameter - extra);
      } else {
        const range = extent(record, 0.5);
        const left = width * 2 + 35;

        label("y · pulse", x + 6, mid + font);
        trace(
          c,
          theme,
          [left, mid + font + 6, w - left - 13, Math.max(10, split - mid - font - 25)],
          ...range,
          times(n, 1),
          [[record.map((v, j) => [j + 1, v])]],
        );
      }
    }
    signs(width, mid + 1);
  } else {
    sphere(stage, cx, cy, size);
    const value = continuous ? f.mean : f.means[stage];
    caption(continuous ? "Atoms" : p.view === "after" && !n ? "Await y" : titles[stage], value, cx, w * 0.48);
    signs(cx, split - 1);
    c.font = font - 1 + "px " + SERIF;
    if (!continuous && stage !== 2) {
      plane(stage, right, cy, size);
      tex("plane", right, font + 1);
    } else {
      const points = continuous ? record.map((r, i) => [(i + 1) * DT, r.mean]) : record.map((v, i) => [i + 1, v]);
      const estimate = continuous ? record.flatMap((r, i) => (r.estimate == null ? [] : [[(i + 1) * DT, r.estimate]])) : [];
      const range = extent(points.concat(estimate).map(([, v]) => v), continuous ? 0.1 : 0.5);
      if (continuous) {
        tex("spin", right - 28, font + 1, css(hues[1], theme.light ? 0.58 : 1));
        if (p.efficiency * p.kappa) {
          tex("fit", right + 24, font + 1, css(hues[0], theme.light ? 0.58 : 1));
          polyline(c, [[right + 36, font - 3], [right + 54, font - 3]], css(hues[0], theme.light ? 0.58 : 1), 2, [5, 4]);
        }
      } else label("y · light discarded", right, font + 1);
      trace(c, theme, [w * 0.53 + 30, 30, w * 0.47 - 51, Math.max(12, split - 72)], ...range, times(n, continuous ? DT : 1), [[points], [estimate, true]]);
      if (continuous) tex("time", right, split - 4);
      else label("pulse", right, split - 3, theme.soft);
    }
  }

  // Pair the detector with its implied estimator distribution.
  const narrow = w < 530;
  const divide = w * (continuous ? 0.61 : 0.53);
  const top = split + (continuous ? 2 * font + 17 : font + 10);
  const height = Math.max(8, bottom - top - (continuous && !narrow ? 35 : 20));
  const start = narrow ? 34 : 49;
  const box = [start, top, divide - start - 14, height];
  const second = [divide + start, top, w - divide - start - (narrow ? 15 : 23), height];
  const centre = second[0] + second[2] / 2;
  const law = f.estimates;
  const title = top - 8;
  if (continuous) {
    tex("record", w / 2, split + font + 1);
    tex("current", start, title, theme.ink, 0);
    const key = start + 6 * (font + 1);
    const wide = box[2] > 16 * font;
    const lineKey = (x, mean) => {
      const colour = mean ? css(hues[1], theme.light ? 0.58 : 1) : theme.soft;
      const length = wide ? 20 : 9;
      polyline(c, [[x, title - font / 3], [x + length, title - font / 3]], colour, mean ? 2.6 : 1);
      if (wide) label(mean ? "10-step mean" : "one step", x + length + (mean ? 3 : 2) * font, title);
      else tex(mean ? "10" : "1", x + length + 3, title, theme.ink, 0);
    };
    lineKey(key + 3, true);
    lineKey(key + (wide ? 8.2 * font : 32), false);
    const line = (name) => record.map((r, i) => [(i + 1) * DT, r[name]]);
    const range = extent(record.map((r) => r.current), 1 / Math.sqrt(DT));
    trace(c, theme, box, ...range, times(n, DT), [[line("average")], [line("current"), false, true]]);
    if (!narrow) tex("time", start + box[2] / 2, bottom - 1);
    if (!law) label(p.kappa * p.efficiency ? "Await record" : "No signal", centre, top + height / 2);
    else {
      const { points, marker } = law;
      tex("law", centre, title);
      const lo = points[0][0], hi = points.at(-1)[0];
      trace(c, theme, second, 0, 1.08 * Math.max(...points.map(([, v]) => v)), [lo, (lo + hi) / 2, hi], [[points]], marker);
    }
  } else {
    const marker = record.at(-1);
    const edge = Math.max(1, Math.ceil(Math.abs(marker ?? 0)), Math.ceil(Math.max(...f.density.map((v, i) => (v > 1e-5 ? Math.abs(i * DY - EDGE) : 0)))));
    const points = f.density.map((v, i) => [(i - EDGE / DY) * DY, v]).filter(([y]) => Math.abs(y) <= edge);
    tex("density", start + box[2] / 2, title);
    trace(c, theme, box, 0, Math.max(...f.density) * 1.07, [-edge, -edge / 2, 0, edge / 2, edge], [[points]], marker);
    tex("pulseLaw", centre, title);
    trace(c, theme, second, 0, Math.max(...law.mass) * 1.07, [-p.count / 2, 0, p.count / 2], [], law.marker, law.mass);
  }
  c.restore();
}
