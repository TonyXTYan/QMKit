// The pictures of demos/quantum-field.js: the race with its trails, a sheet of balls on springs seen from an angle, one wave beside its ladder, and a chart for each.

import { axes, even, legend, round as roundUp, upTo } from "../kit/axes.js";
import { css, phaseColour } from "../kit/colour.js";
import { Recorder, SANS, disc, pixels, polyline } from "../kit/draw.js";
import { Glass } from "./field-glass.js";
import { HBARC, MOST, RACE, RING, SHEET, chanceOf, speedOf, waveOf } from "./quantum-field.js";

const { PI, abs, ceil, cos, floor, hypot, max, min, round, sin, sqrt } = Math;
const HEAVY = 600; // MeV/c², where the springs that hold each ball to its place are drawn in full
const encode = (v) => 255 * (v <= 0.0031308 ? 12.92 * v : 1.055 * min(v, 1) ** (1 / 2.4) - 0.055);
const font = (c, size) => (c.font = `${size}px ${SANS}`);

/** Springs as zigzags, each between two points, in one stroke. */
function springs(c, list, style, width, turns = 4, wide = 3) {
  c.beginPath();
  for (const [[x0, y0], [x1, y1]] of list) {
    const long = hypot(x1 - x0, y1 - y0) || 1;
    const [nx, ny] = [((y0 - y1) / long) * wide, ((x1 - x0) / long) * wide];
    c.moveTo(x0, y0);
    for (let i = 0; i < 2 * turns; i++) {
      const s = (i + 0.5) / (2 * turns);
      const side = i % 2 ? 1 : -1;
      c.lineTo(x0 + (x1 - x0) * s + side * nx, y0 + (y1 - y0) * s + side * ny);
    }
    c.lineTo(x1, y1);
  }
  c.strokeStyle = style;
  c.lineWidth = width;
  c.stroke();
}
/** How strongly the springs are drawn that tie each ball to its place: none without a mass. */
const tie = (mass, most = 0.7) => (mass === 0 ? 0 : most * (0.12 + 0.88 * min(mass / HEAVY, 1)));

// --- the race ---------------------------------------------------------------------------------------------------------------------------------
export function lanes({ w, h, room = 0, head = 0 }) {
  const [top, bottom] = [head + 6, h - room - 20];
  const high = max(bottom - top, 40);
  const small = w < 520;
  const light = 0.15 * high;
  const line = 0.35 * high;
  return { left: small ? 10 : 22, right: w - (small ? 10 : 22), small, light: [top, light], line: [top + light, line], map: [top + light + line + 14, max(high - light - line - 14, 10)] };
}

function race(c, state) {
  const { frame: { race: it, trail, mass, t }, params, theme, w, keep } = state;
  const at = lanes(state);
  const { left, right, small } = at;
  const X = (v) => left + ((v - RACE.from) / (RACE.to - RACE.from)) * (right - left);
  const heavy = max(...it.density) || 1;
  for (const v of [0, RACE.end]) polyline(c, [[X(v), at.light[0]], [X(v), at.line[0] + at.line[1]]], theme.line, 1);

  // Light, as thick as it is bright.
  const [lightTop, lightHigh] = at.light;
  const middle = lightTop + 0.56 * lightHigh;
  const bright = max(...it.flash) || 1;
  const thick = (v) => (0.38 * lightHigh * v) / bright;
  polyline(c, [[left, middle], [right, middle]], theme.line, 1);
  c.beginPath();
  it.flash.forEach((v, j) => c[j ? "lineTo" : "moveTo"](X(it.x[j]), middle - thick(v)));
  for (let j = it.flash.length - 1; j >= 0; j--) c.lineTo(X(it.x[j]), middle + thick(it.flash[j]));
  c.closePath();
  c.fillStyle = theme.strong;
  c.fill();

  // The line of balls. A ripple moves them. With one particle the mean of each stays where it is, and the bars are the energy.
  const [lineTop, lineHigh] = at.line;
  const rest = lineTop + 0.52 * lineHigh;
  const floorAt = lineTop + 0.97 * lineHigh;
  const one = params.state === "particle";
  const scale = (0.33 * lineHigh) / it.peak;
  const step = RACE.step * (small ? 2 : 1);
  const balls = [];
  for (let j = 1; j < it.x.length; j += step) balls.push([X(it.x[j]), rest - (one ? 0 : scale * it.phi[j]), j]);
  const pull = tie(mass);
  if (pull) springs(c, balls.map(([x, y]) => [[x, floorAt], [x, y]]), theme.veil(0.6 * pull), 0.8 + 0.5 * pull, 4, small ? 1.6 : 2.2);
  if (pull) polyline(c, [[left, floorAt], [right, floorAt]], theme.veil(0.6 * pull), 1);
  if (one) {
    const most = max(...it.energy) || 1;
    const wide = (X(it.x[1]) - X(it.x[0])) * 1.15;
    it.energy.forEach((v, j) => {
      if (v < 0.004 * most) return;
      c.fillStyle = css(phaseColour(it.re[j], it.im[j]));
      c.fillRect(X(it.x[j]) - wide / 2, rest - (0.33 * lineHigh * v) / most, wide, (0.33 * lineHigh * v) / most);
    });
  }
  polyline(c, balls.map(([x, y]) => [x, y]), theme.soft, 1);
  for (const [x, y, j] of balls) disc(c, x, y, small ? 1.9 : 2.7, it.density[j] > 0.02 * heavy ? css(phaseColour(it.re[j], it.im[j])) : theme.bar);

  // Where each has got to, and how far apart they are.
  const [a, b] = [X(it.place), X(it.light)];
  font(c, small ? 11 : 12.5);
  c.textBaseline = "alphabetic";
  c.fillStyle = theme.ink;
  c.textAlign = "left";
  c.fillText("Light", left, lightTop + 11);
  c.fillText(one ? "One particle" : "The ripple", left, lineTop + 12);
  const behind = it.light - it.place;
  if (t > 0) {
    const y = lineTop + 4;
    if (b - a > 6) {
      polyline(c, [[a, y], [b, y]], theme.ink, 1.4);
      for (const x of [a, b]) polyline(c, [[x, y - 4], [x, y + 4]], theme.ink, 1.4);
    }
    const words = mass === 0 ? "level with light" : behind < 0.05 ? "level with light, very nearly" : `${behind.toFixed(1)} fm behind`;
    const wide = c.measureText(words).width;
    const x = b - a > 6 ? min((a + b) / 2, right - wide / 2) : min(b, right - wide / 2);
    c.textAlign = "center";
    c.fillText(words, max(x, left + wide / 2 + (small ? 66 : 84)), y + 17);
  }

  // The trails: place across, time downwards. What is still to come is faint.
  const [y0, high] = at.map;
  const now = (t / RACE.end) * high;
  if (keep.trail !== trail) [keep.trail, keep.serial] = [trail, (keep.serial ?? 0) + 1];
  pixels(c, {
    width: trail.wide, height: trail.high, at: [left, y0, right - left, high], keep: (keep.map ??= {}), key: `${keep.serial} ${theme.name}`,
    fill: (out) => {
      const { data } = trail;
      let most = 0;
      for (let q = 0; q < data.length; q += 2) most = max(most, data[q] ** 2 + data[q + 1] ** 2);
      for (let q = 0; q < trail.wide * trail.high; q++) {
        const [re, im] = [data[2 * q], data[2 * q + 1]];
        const s = min((1.15 * (re * re + im * im)) / most, 1) ** 0.7;
        const colour = phaseColour(re, im);
        for (let k = 0; k < 3; k++) out[4 * q + k] = theme.tone(k, 0) * (1 - s) + encode(colour[k]) * s;
        out[4 * q + 3] = 255;
      }
    },
  });
  c.fillStyle = theme.sheer(0.72); // over what is still to come
  c.fillRect(left, y0 + now, right - left, high - now);
  polyline(c, [[X(0), y0], [X(RACE.end), y0 + high]], theme.strong, 1.6);
  const own = it.speed * RACE.end;
  if (behind > 0.02 * t || t === 0) polyline(c, [[X(0), y0], [X(own), y0 + high]], theme.veil(0.75), 1.2, [3, 4]);
  polyline(c, [[left, y0 + now], [right, y0 + now]], theme.veil(0.45), 1);
  disc(c, b, y0 + now, 4, theme.strong);
  if (mass > 0) disc(c, a, y0 + now, 4, theme.paper, theme.strong, 1.6);
  font(c, small ? 10.5 : 11.5);
  c.fillStyle = theme.soft;
  c.textAlign = "left";
  c.fillText(`0 fm`, X(0), y0 + high + 14);
  c.textAlign = "right";
  c.fillText(`${RACE.end} fm`, X(RACE.end), y0 + high + 14);
  c.textAlign = "center";
  c.fillText(small ? "place" : "place, with time running down", X(RACE.end / 2), y0 + high + 14);
}

/** Speed against mass, at this momentum. The dot is the particle in the picture. */
function speeds(c, { frame: { mass, race: it }, params, theme, w, h }) {
  font(c, 11);
  const box = [38, 8, w - 50, h - 42];
  const [x, y, wide, high] = box;
  const [X, Y] = [(m) => x + (wide * m) / HEAVY, (v) => y + high * (1 - v / 1.08)];
  axes(c, theme, box, {
    bottom: { at: X, ticks: [0, 150, 300, 450, 600].map((v) => [v, String(v)]), name: "mass, MeV/c²" },
    left: { at: Y, ticks: [[0, "0"], [0.5, "½ c"], [1, "c"]] },
  });
  polyline(c, [[x, Y(1)], [x + wide, Y(1)]], theme.soft, 1, [4, 4]);
  polyline(c, Array.from({ length: 121 }, (_, i) => [X((HEAVY * i) / 120), Y(speedOf((HEAVY * i) / 120, params.momentum))]), theme.strong, 2);
  disc(c, X(mass), Y(it.speed), 4.5, theme.paper, theme.strong, 2);
}

// --- a sheet of balls on springs --------------------------------------------------------------------------------------------------------------
/** The places of a sheet on the picture, seen from an angle, without perspective. */
export function lookAt({ w, h, room = 0, head = 0, angle: { yaw, pitch } }, size, up) {
  const [cy, sy, cp, sp] = [cos(yaw), sin(yaw), cos(pitch), sin(pitch)];
  const [top, bottom] = [head + 4, h - room - 6];
  const across = size * (abs(cy) + abs(sy));
  const deep = size * (abs(cy) + abs(sy)) * abs(sp) + 2 * up * cp;
  const scale = min((w - 16) / across, max(bottom - top, 20) / deep);
  const [x0, y0] = [w / 2, (top + bottom) / 2];
  return {
    scale,
    turn: [cy, sy, cp, sp],
    middle: [x0, y0],
    put: (x, y, z) => [x0 + scale * (x * cy + y * sy), y0 - scale * ((y * cy - x * sy) * sp + z * cp)],
    far: (x, y) => y * cy - x * sy,
    /** The place on the sheet at rest under a point of the picture. */
    under: (px, py) => {
      const [u, v] = [(px - x0) / scale, (y0 - py) / scale / (sp || 1e-9)];
      return [u * cy - v * sy, u * sy + v * cy];
    },
  };
}

/** The sheet by the graphics card, onto the picture. False where there is none for it. */
function byCard(c, state, it, eye) {
  const { keep, theme, w, h, still, ratio } = state;
  if (keep.glass === undefined) {
    try {
      keep.glass = still || c instanceof Recorder ? null : new Glass(document.createElement("canvas"));
    } catch {
      keep.glass = null;
    }
  }
  if (!keep.glass?.draw({ ...it, eye, theme, w, h, ratio })) return false;
  c.drawImage(keep.glass.canvas, 0, 0, w, h);
  return true;
}
/** Gives back what a picture has kept on the card. */
export function forget(keep) {
  keep.glass?.destroy();
  delete keep.glass;
}
/** As many balls as strokes can draw in time: all, or every second, fourth and so on. */
function thinner(heights, n) {
  let by = 1;
  while ((n - 1) / by > 48) by *= 2;
  if (by === 1) return { heights, n };
  const m = (n - 1) / by + 1;
  return { n: m, heights: Float32Array.from({ length: m * m }, (_, q) => heights[by * (floor(q / m) * n + (q % m))]) };
}
/** The sheet square by square from the back, each with the ball at its farthest corner. */
function byStrokes(c, state, { heights: all, n: many, size, raise, relief }, eye) {
  const { theme, keep } = state;
  const { heights, n } = thinner(all, many);
  const place = (i) => (i / (n - 1) - 0.5) * size;
  const points = [];
  for (let j = 0, q = 0; j < n; j++) for (let i = 0; i < n; i++, q++) points.push(eye.put(place(i), place(j), raise * heights[q]));
  const cell = size / (n - 1);
  const key = `${n} ${state.angle.yaw}`;
  if (keep.order?.key !== key) {
    const list = [];
    for (let j = 0; j < n - 1; j++) for (let i = 0; i < n - 1; i++) list.push([eye.far(place(i) + cell / 2, place(j) + cell / 2), j * n + i]);
    keep.order = { key, list: list.sort((a, b) => b[0] - a[0]).map(([, q]) => q) };
  }
  // Which corner of a square is the farthest: its ball is drawn once all that lies behind it has been.
  const corners = [0, 1, n + 1, n];
  const back = corners.reduce((a, b) => (eye.far(b % n, floor(b / n)) > eye.far(a % n, floor(a / n)) ? b : a));
  const ball = min(max(0.085 * cell * eye.scale, 0.7), 2.4);
  const shades = (keep.shades?.theme === theme.name ? keep.shades : (keep.shades = { theme: theme.name, list: Array.from({ length: 256 }, (_, i) => `rgb(${[0, 1, 2].map((k) => round(theme.tone(k, i / 255))).join(" ")})`) })).list;
  c.lineWidth = 0.7;
  c.strokeStyle = theme.veil(0.16);
  const dot = theme.veil(0.6);
  for (const q of keep.order.list) {
    const slope = (raise * (heights[q + n] + heights[q + n + 1] - heights[q] - heights[q + 1])) / (2 * cell);
    const other = (raise * (heights[q + 1] + heights[q + n + 1] - heights[q] - heights[q + n])) / (2 * cell);
    // Lit from one side, and more so than a real sheet, or a low ripple could not be seen.
    const lit = Math.tanh(relief * (0.8 * other - 0.6 * slope)) + 0.35 * Math.tanh(relief * raise * heights[q]);
    const s = min(max(theme.light ? 0.16 - 0.2 * lit : 0.17 + 0.3 * lit, 0.02), 0.85);
    c.beginPath();
    corners.forEach((k, i) => c[i ? "lineTo" : "moveTo"](points[q + k][0], points[q + k][1]));
    c.closePath();
    c.fillStyle = shades[round(255 * s)];
    c.fill();
    c.stroke();
    const [x, y] = points[q + back];
    c.fillStyle = dot;
    c.fillRect(x - ball, y - ball, 2 * ball, 2 * ball);
  }
}

function sheet(c, state, { heights, n, size, raise, up, mass, relief = 1, fronts = [] }) {
  const { theme, w } = state;
  const eye = lookAt(state, size, up);
  const it = { heights, n, size, raise, relief };
  if (!byCard(c, state, it, eye)) byStrokes(c, state, it, eye);
  // Under the two near edges, the springs that hold each ball to its place.
  const place = (i) => (i / (n - 1) - 0.5) * size;
  const cell = size / (n - 1);
  const pull = tie(mass);
  const low = -0.8 * up;
  const top = ([i, j]) => eye.put(place(i), place(j), raise * heights[j * n + i]);
  const rim = (fixed, along) => Array.from({ length: n }, (_, i) => (along ? [i, fixed] : [fixed, i]));
  const near = [rim(eye.far(0, 0) < eye.far(0, 1) ? 0 : n - 1, true), rim(eye.far(0, 0) < eye.far(1, 0) ? 0 : n - 1, false)];
  for (const edge of near) {
    const every = ceil(n / (w < 520 ? 14 : 26));
    if (pull) {
      const held = edge.filter((_, k) => k % every === 0).map((at) => [top(at), eye.put(place(at[0]), place(at[1]), low)]);
      springs(c, held, theme.veil(pull), 1, 4, min(0.22 * every * cell * eye.scale, 3));
      polyline(c, [edge[0], edge.at(-1)].map(([i, j]) => eye.put(place(i), place(j), low)), theme.veil(0.8 * pull), 1);
    }
    polyline(c, edge.map(top), theme.soft, 1.2);
  }
  // Light, let go at the edge of each poke at the same moment.
  for (const { x, y, r } of fronts) {
    let run = [];
    const done = () => {
      if (run.length > 1) polyline(c, run, theme.strong, 2.2);
      run = [];
    };
    for (let i = 0; i <= 180; i++) {
      const [px, py] = [x + r * cos((PI * i) / 90), y + r * sin((PI * i) / 90)];
      if (max(abs(px), abs(py)) <= size / 2) run.push(eye.put(px, py, 0));
      else done();
    }
    done();
  }
  return eye;
}

export const RAISE = { poke: 3, vacuum: 0.62 };
function poke(c, state) {
  const { frame: { heights, n, fronts, mass } } = state;
  sheet(c, state, { heights, n, size: SHEET.size, raise: RAISE.poke, up: 2.2, mass, fronts, relief: 2.6 });
  tag(c, state, fronts.length ? "ring: light" : "press on the sheet");
}
function tag(c, { theme, w, head = 0 }, words) {
  font(c, w < 520 ? 11 : 12.5);
  c.textAlign = "left";
  c.textBaseline = "alphabetic";
  c.fillStyle = theme.soft;
  c.fillText(words, w < 520 ? 10 : 20, head + 18);
}
function vacuum(c, state) {
  const { frame: { heights, n, mass, step } } = state;
  sheet(c, state, { heights, n, size: 12 * (1 - 1 / n), raise: RAISE.vacuum, up: 1.9, mass, relief: 0.9 });
  tag(c, state, `one measurement of empty space, a ball every ${step.toFixed(2)} fm`);
}

/** The last poke along a line from its middle, with the place where light has got to. */
function cut(c, { frame: { cut: it, radius, step }, theme, w, h }) {
  font(c, 11);
  const box = [14, 8, w - 26, h - 42];
  const [x, y, wide, high] = box;
  const reach = 20;
  const X = (r) => x + (wide * r) / reach;
  axes(c, theme, box, { bottom: { at: X, ticks: [0, 5, 10, 15, 20].map((v) => [v, String(v)]), name: "distance from the poke, fm" } });
  polyline(c, [[x, y + high / 2], [x + wide, y + high / 2]], theme.line, 1);
  if (!it) return;
  const values = Array.from(it.radii).slice(0, floor(reach / step) + 1);
  const most = max(...values.map(abs), 0.05);
  const front = radius + it.age;
  if (front < reach) polyline(c, [[X(front), y], [X(front), y + high]], theme.strong, 1.4, [4, 3]);
  const line = values.map((v, i) => [i * step, v]).filter(([r]) => r < front);
  if (front < reach) line.push([front, 0], [reach, 0]);
  polyline(c, line.map(([r, v]) => [X(r), y + high / 2 - (0.45 * high * v) / most]), theme.strong, 2);
  c.fillStyle = theme.ink;
  c.textAlign = front > 0.75 * reach ? "right" : "left";
  if (front < reach) c.fillText("light", X(front) + (front > 0.75 * reach ? -5 : 5), y + 13);
}

/** How much the field at two places has in common, against how far apart they are. */
function likeness(c, { frame: { correlation, seen, step }, theme, w, h }) {
  font(c, 11);
  const box = [40, 8, w - 52, h - 42];
  const [x, y, wide, high] = box;
  const reach = 5;
  const top = correlation[0];
  const [X, Y] = [(r) => x + (wide * r) / reach, (v) => y + high * (1.12 - v / top) / 1.42];
  axes(c, theme, box, { bottom: { at: X, ticks: [0, 1, 2, 3, 4, 5].map((v) => [v, String(v)]), name: "distance, fm" }, left: { at: Y, ticks: [[0, "0"], [top, "same"]] } });
  polyline(c, [[x, Y(0)], [x + wide, Y(0)]], theme.line, 1);
  const inside = (list) => Array.from(list, (v, j) => [j * step, v]).filter(([r]) => r <= reach);
  polyline(c, inside(correlation).map(([r, v]) => [X(r), Y(v)]), theme.strong, 2);
  for (const [r, v] of inside(seen)) disc(c, X(r), Y(min(max(v, -0.28 * top), 1.1 * top)), 3, theme.paper, theme.soft, 1.5);
  legend(c, theme, [["on average", theme.strong], ["this one", theme.soft, 3]], [x + 0.4 * wide, y + 16, 0.6 * wide]);
}

// --- one wave and its ladder --------------------------------------------------------------------------------------------------------------------
const FAR = 5.2; // in units of the lowest state's width
const HAZE = { half: 120, high: 160, fine: 400 }; // pixels of the picture of it, across half a wave at most and down, and places of the oscillator that it is looked up from
/** Where each ball might be found: as many curves as the oscillator has places, each as strong as its chance, and closer together where the wave is low. */
function haze(c, { frame: { wave: { n }, angle }, params: { state: kind, quanta }, theme, keep }, [x, y, wide, tall], rest, scale) {
  const { half, high: down, fine } = HAZE;
  const part = n ? ceil(half / n) : 1; // every half wave is the one before in a mirror, so one is worked out
  const across = n ? 2 * n * part : 1;
  pixels(c, {
    width: across, height: down, at: [x, y, wide, tall], keep: (keep.haze ??= {}), key: [kind, quanta, n, kind === "ripple" ? angle : 0, tall, scale, theme.name].join(),
    fill: (out) => {
      // How much gets through one curve, as a logarithm, over the places from −FAR to FAR.
      const thin = Float64Array.from({ length: fine + 1 }, (_, i) => 1.5 * Math.log(1 - min(0.62 * chanceOf(kind, quanta, angle, ((2 * i) / fine - 1) * FAR), 0.6)));
      for (let i = 0; i < part; i++) {
        const swing = n ? cos((PI * (i + 0.5)) / part) : 1;
        const low = max(abs(swing), (1.2 * tall) / down / scale); // or a line there would fall between two pixels
        const by = ((swing < 0 ? -1 : 1) * fine) / (2 * FAR * low * scale);
        for (let j = 0; j < down; j++) {
          const at = fine / 2 + by * (rest - y - ((j + 0.5) * tall) / down);
          const k = floor(at);
          const a = k < 0 || k >= fine ? 0 : (1 - Math.exp((thin[k] + (at - k) * (thin[k + 1] - thin[k])) / low));
          const [r, g, b] = [theme.tone(0, a), theme.tone(1, a), theme.tone(2, a)];
          for (let m = 0; m < across; m += part) { // the odd ones are mirrored
            const q = 4 * (j * across + m + ((m / part) % 2 ? part - 1 - i : i));
            out[q] = r;
            out[q + 1] = g;
            out[q + 2] = b;
            out[q + 3] = 255;
          }
        }
      }
    },
  });
}
function wave(c, state) {
  const { frame: { wave: it, mass, angle, chances }, params, theme, w, h, room = 0, head = 0 } = state;
  const small = w < 620;
  const [top, bottom] = [head + 24, h - room - 14];
  const high = max(bottom - top, 40);
  const box = small ? [14, top, w - 28, 0.46 * high] : [24, top + 0.08 * high, 0.56 * w - 24, 0.8 * high];
  const rungs = small ? [34, top + 0.56 * high, w - 68, 0.4 * high] : [0.56 * w + 46, top + 4, 0.44 * w - 76, high - 8];
  const { state: kind, quanta } = params;

  const [x, y, wide, tall] = box;
  const rest = y + 0.45 * tall;
  const scale = (0.44 * tall) / FAR;
  const X = (s) => x + s * wide;
  const bend = max(2, 24 * it.n);
  const shape = (q, points = bend) => Array.from({ length: points + 1 }, (_, i) => [X(i / points), rest - scale * q * cos(2 * PI * it.n * (i / points))]);
  const free = it.omega === 0; // no mass and no crest: nothing pulls the line back, so there is no oscillator
  if (!free) haze(c, state, box, rest, scale);
  const mean = kind === "ripple" && !free ? sqrt(2 * quanta) * cos(angle) : 0;
  const balls = shape(mean, small ? 24 : 36);
  const pull = tie(mass);
  const floorAt = y + tall;
  if (pull) {
    springs(c, balls.map((at) => [[at[0], floorAt], at]), theme.veil(0.55 * pull), 1, 5, 2.4);
    polyline(c, [[x, floorAt], [x + wide, floorAt]], theme.veil(0.6 * pull), 1);
  }
  polyline(c, balls, theme.soft, 1.2);
  for (const [bx, by] of balls) disc(c, bx, by, small ? 2.4 : 3.2, theme.strong);
  font(c, small ? 11 : 12.5);
  c.textBaseline = "alphabetic";
  c.textAlign = "left";
  c.fillStyle = theme.ink;
  c.fillText(free ? "The whole line, with nothing to pull it back" : it.n === 0 ? "The whole line swings in step" : `${it.n} ${it.n === 1 ? "wave" : "waves"} along the line`, x, y - 8);

  // The ladder: a rung for every particle, with the chance to find so many.
  const [lx, ly, lw, lh] = rungs;
  const E = (e) => ly + lh * (1 - e / (MOST + 1.1));
  const Q = (q) => lx + lw * (0.36 + (0.36 * q) / 3.8);
  if (free) {
    polyline(c, [[Q(-3.72), E(0)], [Q(3.72), E(0)]], theme.rule, 1.4);
    c.fillStyle = theme.soft;
    c.textAlign = "center";
    c.fillText("no rungs", Q(0), E(0) - 12);
    return;
  }
  polyline(c, Array.from({ length: 61 }, (_, i) => (i / 30 - 1) * 3.72).map((q) => [Q(q), E((q * q) / 2)]), theme.rule, 1.4);
  for (let n = 0; n <= MOST; n++) {
    const reach = sqrt(2 * n + 1);
    const p = chances[n];
    polyline(c, [[Q(-reach), E(n + 0.5)], [Q(reach), E(n + 0.5)]], p > 0.5 ? theme.strong : theme.soft, p > 0.5 ? 2.4 : 1);
    c.fillStyle = theme.bar;
    c.fillRect(lx + 0.78 * lw, E(n + 0.5) - 3.5, 0.22 * lw * p, 7);
    c.fillStyle = theme.soft;
    c.textAlign = "right";
    font(c, 11);
    c.fillText(String(n), lx + 0.76 * lw, E(n + 0.5) + 4);
  }
  const level = quanta + 0.5;
  const lift = (0.8 * lh) / (MOST + 1.1);
  polyline(c, Array.from({ length: 121 }, (_, i) => (i / 60 - 1) * FAR).filter((q) => abs(q) < 3.95).map((q) => [Q(q), E(level) - lift * chanceOf(kind, quanta, angle, q)]), theme.strong, 1.8);
  // The first rung, with what it costs.
  const [mid, x1] = [(E(0.5) + E(1.5)) / 2, Q(1.9)];
  polyline(c, [[x1, E(0.5)], [x1, E(1.5)]], theme.ink, 1.2);
  for (const e of [0.5, 1.5]) polyline(c, [[x1 - 3, E(e)], [x1 + 3, E(e)]], theme.ink, 1.2);
  font(c, small ? 11 : 12);
  c.fillStyle = theme.ink;
  c.textAlign = "left";
  c.fillText(`${round(it.energy)} MeV`, x1 + 6, mid + 4);
  c.fillStyle = theme.soft;
  c.textAlign = "right";
  c.fillText("particles", lx + 0.78 * lw, ly - 6 + (small ? 4 : 0));
}

/** Energy against momentum: a dot for every wave of the line, the bent curve of a mass and the straight one of light. */
function energies(c, { frame: { wave: it, mass }, theme, w, h }) {
  font(c, 11);
  const box = [46, 8, w - 58, h - 42];
  const [x, y, wide, high] = box;
  const most = waveOf(0, MOST + 2).momentum * 1.04;
  const top = roundUp(hypot(most, HEAVY));
  const [X, Y] = [(p) => x + (wide * p) / most, (e) => y + high * (1 - e / top)];
  axes(c, theme, box, { bottom: { at: X, ticks: even(0, most, 5), name: "momentum, MeV/c" }, left: { at: Y, ticks: upTo(top).filter((_, i) => i % 2 === 0) } });
  polyline(c, [[X(0), Y(0)], [X(most), Y(most)]], theme.soft, 1, [4, 4]);
  polyline(c, Array.from({ length: 61 }, (_, i) => (most * i) / 60).map((p) => [X(p), Y(hypot(p, mass))]), theme.strong, 2);
  for (let n = 0; n <= MOST + 2; n++) {
    const { momentum, energy } = waveOf(mass, n);
    disc(c, X(momentum), Y(energy), n === it.n ? 5 : 2.6, n === it.n ? theme.paper : theme.strong, theme.strong, 2);
  }
  legend(c, theme, [["this mass", theme.strong], ["none", theme.soft, 1, [4, 4]]], [x + 0.5 * wide, y + high - 8, 0.5 * wide]);
}

const STAGES = { race, poke, modes: wave, vacuum };
const CHARTS = { race: speeds, poke: cut, modes: energies, vacuum: likeness };
export const draw = (c, state) => STAGES[state.frame.show](c, state);
export const chart = (c, state) => CHARTS[state.frame.show](c, state);
export { HBARC, RING };
