// The picture of a ball that a linear map has squeezed and moved, r → m·r + b, inside the ball that it was: for a `Globe` of kit/globe.js.
// It is drawn from the map alone, so one that is flat, or has shrunk to a line or a point, is no trouble.

import { phaseColour, tabled } from "../kit/colour.js";
import { pixels, polyline } from "../kit/draw.js";
import { moved } from "./qubit-noise.js";

const { PI, abs, ceil, cos, floor, hypot, max, min, sin, sqrt } = Math;
const LIGHT = [-0.4, 0.62, 0.67]; // to the right, up and towards the eye, as for the skin of a globe
const LEAST = 1.3; // points: thinner than this it could not be seen
// The bytes of linear light from 0 to 1, and the hues of a turn, worked out once.
const SHADES = 2048;
const BYTES = Uint8ClampedArray.from({ length: SHADES + 1 }, (_, i) => {
  const v = i / SHADES;
  return 255 * (v <= 0.0031308 ? 12.92 * v : 1.055 * v ** (1 / 2.4) - 0.055);
});
const HUES = 720;
const WHEEL = new Float64Array(3 * HUES);
tabled(() => { for (let i = 0; i < HUES; i++) WHEEL.set(phaseColour(cos((2 * PI * i) / HUES), sin((2 * PI * i) / HUES)), 3 * i); });
const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];

/**
 * What the map looks like from where the globe is seen: `rim(angle)`, its outline on the picture, and `over(x, y)`, the point u of the unit ball whose
 * image lies nearest to the eye there, written into `u`, or null outside.
 */
export function seen(globe, { m, b }) {
  const rows = [m.slice(0, 3), m.slice(3, 6), m.slice(6, 9)];
  const through = (way) => [0, 1, 2].map((j) => way[0] * rows[0][j] + way[1] * rows[1][j] + way[2] * rows[2][j]);
  const [g, h, back] = [through(globe.right), through(globe.up), through(globe.back)];
  const thin = (LEAST / globe.radius) ** 2;
  const [p, q, r] = [dot(g, g) + thin, dot(g, h), dot(h, h) + thin]; // the outline is the ellipse of this matrix
  const det = p * r - q * q;
  let depth = cross(g, h);
  const long = hypot(...depth);
  depth = long > 1e-9 ? depth.map((v) => v / long) : [0, 0, 0];
  if (dot(depth, back) < 0) depth = depth.map((v) => -v);
  const [x0, y0] = globe.put(b);
  const root = sqrt(det);
  const both = sqrt(p + r + 2 * root); // the root of the matrix, by the rule for two rows
  return {
    at: [x0, y0], reach: [sqrt(p) * globe.radius, sqrt(r) * globe.radius],
    rim: (a) => [x0 + (globe.radius * ((p + root) * cos(a) + q * sin(a))) / both, y0 - (globe.radius * (q * cos(a) + (r + root) * sin(a))) / both],
    /** Fills `u` with the middle of what lies behind each other there, and says how far out that is, squared: 1 at the rim. */
    middle(x, y, u) {
      const [s, t] = [(x - x0) / globe.radius, (y0 - y) / globe.radius];
      const [k, l] = [(r * s - q * t) / det, (p * t - q * s) / det];
      for (let i = 0; i < 3; i++) u[i] = k * g[i] + l * h[i];
      return s * k + t * l;
    },
    over(x, y, u = [0, 0, 0]) {
      const [s, t] = [(x - x0) / globe.radius, (y0 - y) / globe.radius];
      const [k, l] = [(r * s - q * t) / det, (p * t - q * s) / det];
      const out = s * k + t * l;
      if (out >= 1) return null;
      const d = sqrt(1 - out);
      for (let i = 0; i < 3; i++) u[i] = k * g[i] + l * h[i] + d * depth[i];
      return u;
    },
  };
}
/** The way out of the image at the image of u, not yet one long: the matrix of cofactors times u, which is there for flat maps too. */
const cofactors = ({ m: [a, b, c, d, e, f, g, h, i] }) => [e * i - f * h, f * g - d * i, d * h - e * g, c * h - b * i, a * i - c * g, b * g - a * h, b * f - c * e, c * d - a * f, a * e - b * d];

/** How many states of `ballCloud` lie behind each other at the share √s of the way out to the rim, against the middle. */
export const thickness = (s, rest) => (s < 1 ? (1 - s) ** (rest - 1.5) : 0);
/**
 * The same ball as a cloud, by how many states lie where. `rest` is how many levels the rest of a larger system has, of which the qubit is a part. If that system is
 * in a pure state picked at random, all alike, the qubit's own states fill the ball with the density (1 − r²)^(rest − 2), so evenly for rest = 2, and for more the
 * nearer to a bell curve. Seen through, that is (1 − s)^(rest − 3/2) at the share √s of the way out to the rim. A linear map moves the states and none is lost, so the
 * cloud keeps its form on the ellipse. The thickest place of each picture has the same brightness. Hue is the phase of the mean state along the line of sight.
 */
export function ballCloud(c, globe, theme, image, { rest = 6, keep, key = "", most = 170 }) {
  const view = seen(globe, image);
  const [w, h] = view.reach;
  const [x0, y0] = [view.at[0] - w - 1, view.at[1] - h - 1];
  const [wide, high] = [2 * w + 2, 2 * h + 2];
  const fine = min(1.6, most / max(wide, high));
  const [columns, rows] = [max(2, ceil(wide * fine)), max(2, ceil(high * fine))];
  const { ground } = theme;
  const { m, b } = image;
  const u = [0, 0, 0];
  const fill = (data) => {
    for (let j = 0, q = 0; j < rows; j++) {
      const y = y0 + ((j + 0.5) / rows) * high;
      for (let i = 0; i < columns; i++, q += 4) {
        const s = view.middle(x0 + ((i + 0.5) / columns) * wide, y, u);
        const much = thickness(s, rest);
        const px = m[0] * u[0] + m[1] * u[1] + m[2] * u[2] + b[0];
        const py = m[3] * u[0] + m[4] * u[1] + m[5] * u[2] + b[1];
        const pale = min(1.8 * sqrt(px * px + py * py), 1);
        const at = 3 * (((Math.atan2(py, px) / (2 * PI) + 1) * HUES + 0.5) % HUES | 0);
        for (let k = 0; k < 3; k++) {
          const colour = WHEEL[at + k] * pale + 0.62 * (1 - pale);
          const v = theme.light ? ground[k] - 1.15 * much * (1 - 0.8 * colour) : ground[k] + 0.95 * much * colour;
          data[q + k] = BYTES[v <= 0 ? 0 : v >= 1 ? SHADES : (v * SHADES + 0.5) | 0];
        }
        data[q + 3] = 255;
      }
    }
  };
  pixels(c, { width: columns, height: rows, at: [x0, y0, wide, high], keep, key: [globe.yaw, globe.pitch, columns, rows, theme.name, rest, "cloud", key].join(), fill });
}

/** The circles of the globe round it, without what the image hides: the far halves, where they pass behind, unless it is no solid thing. */
export function circlesRound(c, globe, theme, image, solid = true) {
  const view = seen(globe, image);
  for (const f of [(a) => [cos(a), sin(a), 0], (a) => [cos(a), 0, sin(a)], (a) => [0, cos(a), sin(a)]]) {
    let [run, was] = [[], null];
    const end = () => {
      if (run.length > 1) polyline(c, run, theme.veil(was === "near" ? 0.32 : 0.12), 1);
      run = [];
    };
    for (let i = 0; i <= 120; i++) {
      const p = f((i * PI) / 60);
      const at = globe.put(p);
      const now = globe.near(p) ? "near" : solid && view.over(...at) ? "hidden" : "far";
      if (now !== was) {
        if (run.length && now !== "hidden" && was !== "hidden") run.push(at);
        end();
        was = now;
      }
      if (now !== "hidden") run.push(at);
    }
    end();
  }
}

/**
 * Its lit skin, its circles and its outline. Hue is the phase of the state at each place, and pales towards the axis, where there is none.
 * It covers what is there, so it goes first, and `circlesRound` after it. `keep` and `key` are as in `pixels`. `most` is how many pixels the skin gets each way.
 */
export function ballImage(c, globe, theme, image, { keep, key = "", most = 170 }) {
  const view = seen(globe, image);
  const turn = cofactors(image);
  const facing = ([x, y, z]) => dot([0, 3, 6].map((r) => turn[r] * x + turn[r + 1] * y + turn[r + 2] * z), globe.back) >= 0;
  const [w, h] = view.reach;
  const [x0, y0] = [view.at[0] - w - 1, view.at[1] - h - 1];
  const [wide, high] = [2 * w + 2, 2 * h + 2];
  const fine = min(1.6, most / max(wide, high));
  const [columns, rows] = [max(2, ceil(wide * fine)), max(2, ceil(high * fine))];
  const { ground } = theme;
  const paper = [0, 1, 2].map((k) => theme.tone(k, 0));
  const { m, b } = image;
  const { right, up, back } = globe;
  const u = [0, 0, 0];
  const fill = (data) => {
    // Every pixel in plain numbers, for there are some 100,000 in a frame.
    for (let j = 0, q = 0; j < rows; j++) {
      const y = y0 + ((j + 0.5) / rows) * high;
      for (let i = 0; i < columns; i++, q += 4) {
        for (let k = 0; k < 3; k++) data[q + k] = paper[k];
        data[q + 3] = 255;
        if (!view.over(x0 + ((i + 0.5) / columns) * wide, y, u)) continue;
        const [ux, uy, uz] = [u[0], u[1], u[2]];
        const nx = turn[0] * ux + turn[1] * uy + turn[2] * uz;
        const ny = turn[3] * ux + turn[4] * uy + turn[5] * uz;
        const nz = turn[6] * ux + turn[7] * uy + turn[8] * uz;
        const size = sqrt(nx * nx + ny * ny + nz * nz);
        const d = size > 1e-9 ? abs(nx * back[0] + ny * back[1] + nz * back[2]) / size : 1;
        const lit = size > 1e-9 ? max(((nx * right[0] + ny * right[1]) * LIGHT[0] + (nx * up[0] + ny * up[1] + nz * up[2]) * LIGHT[1]) / size + d * LIGHT[2], 0) : LIGHT[2];
        const px = m[0] * ux + m[1] * uy + m[2] * uz + b[0];
        const py = m[3] * ux + m[4] * uy + m[5] * uz + b[1];
        const round = min(sqrt(px * px + py * py), 1);
        const h = 3 * (((Math.atan2(py, px) / (2 * PI) + 1) * HUES + 0.5) % HUES | 0);
        const edge = 1 - d;
        for (let k = 0; k < 3; k++) {
          const colour = WHEEL[h + k] * round + 0.5 * (1 - round);
          const v = theme.light ? ground[k] - (0.42 + 0.4 * (1 - lit)) * (1 - 0.92 * colour) : ground[k] + (0.13 + 0.46 * lit + 0.3 * edge * edge) * colour;
          data[q + k] = BYTES[v <= 0 ? 0 : v >= 1 ? SHADES : (v * SHADES + 0.5) | 0];
        }
      }
    }
  };
  pixels(c, { width: columns, height: rows, at: [x0, y0, wide, high], keep, key: [globe.yaw, globe.pitch, columns, rows, theme.name, key].join(), fill });

  // Circles of latitude and longitude of the ball that it was, carried along: only the side that faces the eye.
  const line = (f) => {
    let run = [];
    const end = () => {
      if (run.length > 1) polyline(c, run, theme.veil(0.3), 1);
      run = [];
    };
    for (let i = 0; i <= 48; i++) {
      const u = f((i * PI) / 24);
      if (facing(u)) run.push(globe.put(moved(image, u)));
      else end();
    }
    end();
  };
  if (max(w, h) > 5) {
    for (const z of [-0.5, 0, 0.5]) line((a) => [sqrt(1 - z * z) * cos(a), sqrt(1 - z * z) * sin(a), z]);
    for (let k = 0; k < 4; k++) line((a) => [sin(a) * cos((k * PI) / 4), sin(a) * sin((k * PI) / 4), cos(a)]);
  }
  polyline(c, Array.from({ length: 73 }, (_, i) => view.rim((i * PI) / 36)), theme.veil(0.75), 1.5);
}
