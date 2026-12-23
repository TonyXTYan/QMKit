// A wave on a table seen from straight above, with the ground under it: hills and hollows of the potential as shaded relief, and ψ
// in colour on top. On a 2D canvas or in a still, so it needs no WebGL 2 and looks the same everywhere.

import { pixels } from "./draw.js?v=a605257e84";
import { HUES, hues, level } from "./plain.js?v=a605257e84";

/**
 * Where a table that spans `x0` to `x1` and `y0` to `y1` goes in the picture: as large as fits between the rows of buttons, with x
 * to the right, or up where the picture is taller than it is wide. `put(x, y)` is a place in the picture and `find(px, py)` the
 * place on the table under it.
 */
export function lay({ x0, x1, y0, y1 }, { w, h, room = 0, head = 0 }, margin = 12) {
  const top = head ? head + 14 : margin;
  const free = [w - 2 * margin, h - top - (room ? room + 14 : margin)];
  const size = [x1 - x0, y1 - y0];
  const turned = free[1] > free[0];
  const k = turned ? Math.min(free[0] / size[1], free[1] / size[0]) : Math.min(free[0] / size[0], free[1] / size[1]);
  const [wide, tall] = turned ? [size[1] * k, size[0] * k] : [size[0] * k, size[1] * k];
  const [left, up] = [(w - wide) / 2, top + (free[1] - tall) / 2];
  return {
    k, turned, at: [left, up, wide, tall],
    put: (x, y) => (turned ? [left + (y1 - y) * k, up + (x1 - x) * k] : [left + (x - x0) * k, up + (y1 - y) * k]),
    find: (px, py) => (turned ? [x1 - (py - up) / k, y1 - (px - left) / k] : [x0 + (px - left) / k, y1 - (py - up) / k]),
    inside: (px, py) => px >= left && py >= up && px <= left + wide && py <= up + tall,
  };
}

/** One value halfway between each pair along both axes, by Catmull-Rom, so that a wave of five points a turn stays round. */
function finer(a, stride, offset, { ny }, { i0, i1, j0, j1 }, keep) {
  const [ni, nj] = [i1 - i0, j1 - j0];
  const [W, H] = [2 * ni - 1, 2 * nj - 1];
  const out = keep?.length === W * H ? keep : new Float32Array(W * H);
  for (let i = 0; i < ni; i++) {
    for (let j = 0, q = (i + i0) * ny + j0, p = 2 * i * H; j < nj; j++, q++, p += 2) {
      const v = a[stride * q + offset];
      out[p] = v;
      if (j === nj - 1) continue;
      const next = a[stride * (q + 1) + offset];
      const [before, after] = [j ? a[stride * (q - 1) + offset] : v, j < nj - 2 ? a[stride * (q + 2) + offset] : next];
      out[p + 1] = 0.5625 * (v + next) - 0.0625 * (before + after);
    }
  }
  for (let i = 0; i < ni - 1; i++) {
    const [b, c] = [2 * i * H, 2 * (i + 1) * H];
    const [a_, d] = [i ? b - 2 * H : b, i < ni - 2 ? c + 2 * H : c];
    for (let j = 0, p = b + H; j < H; j++, p++) out[p] = 0.5625 * (out[b + j] + out[c + j]) - 0.0625 * (out[a_ + j] + out[d + j]);
  }
  return out;
}

/** How light the bare ground is: grey, lit from the upper left of the picture, so that hills stand up and hollows sink. */
function relief(V, grid, crop, turned, tallest) {
  const h = finer(V, 1, 0, grid, crop);
  const H = 2 * (crop.j1 - crop.j0) - 1;
  const W = h.length / H;
  const out = new Float32Array(h.length);
  const f = (v) => Math.sign(v) * (1 - Math.exp((-2.2 * Math.abs(v)) / tallest));
  for (let q = 0; q < h.length; q++) h[q] = f(h[q]);
  const [lx, ly] = turned ? [0.7, 0.7] : [-0.7, 0.7]; // towards the lamp, in the table's own directions
  for (let i = 0, q = 0; i < W; i++) {
    for (let j = 0; j < H; j++, q++) {
      const v = h[q];
      const sx = h[i < W - 1 ? q + H : q] - h[i ? q - H : q];
      const sy = h[j < H - 1 ? q + 1 : q] - h[j ? q - 1 : q];
      const slope = -(sx * lx + sy * ly);
      const flat = v > 0 ? 0.13 * v : 0.012 * v;
      out[q] = Math.max(flat + 0.42 * Math.max(slope, 0) - 0.1 * Math.max(-slope, 0) + 0.05 * Math.hypot(sx, sy), 0);
    }
  }
  return out;
}

/**
 * Draws `data` (re, im pairs on `grid`) over the ground `V` at the place `on`, which `lay` made. `crop` is the part of the grid that
 * shows, as { i0, i1, j0, j1 }; `tallest` the height of ground that counts as high; `version` goes with what is in V.
 */
export function table(c, { grid, data, V, version, crop, on, theme, keep, gain = 3, tallest = 20 }) {
  const { turned } = on;
  const [W, H] = [2 * (crop.i1 - crop.i0) - 1, 2 * (crop.j1 - crop.j0) - 1];
  const key = `${version} ${turned} ${tallest}`;
  if (keep.ground !== key) {
    keep.ground = key;
    keep.shade = relief(V, grid, crop, turned, tallest);
  }
  keep.re = finer(data, 2, 0, grid, crop, keep.re);
  keep.im = finer(data, 2, 1, grid, crop, keep.im);
  const { re, im, shade } = keep;
  const light = theme.name === "light";
  const turn = HUES / (2 * Math.PI);
  const strength = light ? 0.88 : 1;
  const bright = gain * (light ? 1.6 : 1);
  const [width, height] = turned ? [H, W] : [W, H];
  pixels(c, {
    width, height, at: on.at, keep: (keep.sheet ??= {}),
    fill: (out) => {
      for (let i = 0, q = 0; i < W; i++) {
        for (let j = 0; j < H; j++, q++) {
          const p = 4 * (turned ? (W - 1 - i) * width + (H - 1 - j) : (H - 1 - j) * width + i);
          const [a, b] = [re[q], im[q]];
          const shown = 1 - Math.exp(-bright * Math.sqrt(a * a + b * b));
          const hue = 3 * ((Math.round(Math.atan2(b, a) * turn) + HUES) % HUES);
          const ground = light ? Math.max(1 - 1.5 * shade[q], 0) : shade[q];
          const rest = (1 - shown) * ground;
          out[p] = level(rest + hues[hue] * strength * shown);
          out[p + 1] = level(rest + hues[hue + 1] * strength * shown);
          out[p + 2] = level(rest + hues[hue + 2] * strength * shown);
          out[p + 3] = 255;
        }
      }
    },
  });
}
