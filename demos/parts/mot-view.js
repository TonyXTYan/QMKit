// Pictures of a magneto-optical trap: the beams, the coils and every atom in space, a camera on the middle, and under them the atoms' speeds with the two bands in which the light
// is on resonance. Places come from `plan`, which hands use too. An atom has the colour of its light and glows as much as it scatters.

import { css } from "../kit/colour.js";
import { disc, polyline } from "../kit/draw.js";
import { EDGE } from "./mot.js";
import { light } from "../kit/light.js";

const { PI, abs, cos, floor, hypot, log, max, min, sin, sqrt } = Math;
const [ACROSS, UP] = [2 * EDGE + 1, 30.5]; // mm of the scene that show
const COILS = { radius: 14, off: 12.12 }; // apart by √3 radii, as such a pair is wound
/** What the two sliders on the picture set, from the least to the most, and by ratios. */
export const FADERS = { power: { least: 0.02, most: 10, called: "Power" }, gradient: { least: 2, most: 60, called: "Field" } };
export const shareOf = (name, v) => log(v / FADERS[name].least) / log(FADERS[name].most / FADERS[name].least);
export const valueAt = (name, share) => FADERS[name].least * (FADERS[name].most / FADERS[name].least) ** min(max(share, 0), 1);

/** Where everything goes: the scene, the speeds under it with the same x, the camera, and the sliders. */
export function plan({ w, h, head = 0, room = 0, hands = false }) {
  const top = head ? head + 18 : 14;
  const tall = h - top - (room ? room + 12 : 10);
  const small = min(w, tall) < 330;
  const side = hands ? (w < 520 ? 40 : 54) : 0;
  const low = min(max(0.33 * tall, 60), 230);
  const gap = small ? 4 : 10;
  const high = tall - low - gap;
  const free = w - 20 - (side ? side + 8 : 0);
  let k = min(free / ACROSS, high / UP);
  // With room beside the scene the camera stands there, and otherwise in its corner.
  let beside = free - k * ACROSS;
  if (beside < 120 && beside > 0) k = free / ACROSS;
  beside = free - k * ACROSS;
  const wide = k * ACROSS;
  const lens = beside >= 120 ? min(beside - 14, high, 300) : min(0.36 * wide, 0.5 * high, 150);
  const x = 10;
  const scene = { x, y: top, w: wide, h: high };
  const camera = beside >= 120 ? { x: x + wide + 14, y: top, s: lens } : { x: x + wide - lens - 4, y: top + 4, s: lens };
  const bars = side ? Object.keys(FADERS).map((name, i) => ({ name, x: w - side - 6, w: side, y: top + i * (tall / 2 + 2) + 18, h: tall / 2 - 40 })) : [];
  return { k, scene, camera, small, bars, beside: beside >= 120, speeds: { x, y: top + high + gap, w: wide, h: low } };
}
const inside = ({ x, y, w, h }, p) => p.x >= x && p.x <= x + w && p.y >= y && p.y <= y + h;
/** What lies under a point: a slider, the speeds, or the scene. */
export function under(p, state) {
  const all = plan({ ...state, hands: true }); // where there is a hand there are sliders
  const bar = all.bars.find((b) => p.x >= b.x - 6 && p.y >= b.y - 14 && p.y <= b.y + b.h + 20);
  if (bar) return { bar, all };
  if (inside(all.speeds, p)) return { speeds: all.speeds, all };
  return inside({ ...all.scene, w: all.scene.w + 400 }, p) ? { scene: all.scene, all } : null;
}
/** How many linewidths the laser moves if a hand goes from the middle of the lower picture to its edge. For most atoms the band stays under the hand. */
export const PULL = 14.5;

/** The colour of the atoms' light. Nobody sees helium's, so that is drawn in the colour of the paper's opposite. */
const tint = ({ wave }, theme, gain = 1) => (wave > 1000 ? theme.ink : css(light(wave), (theme.light ? 0.5 : 1.15) * gain));
const faint = (colour, a) => {
  const m = /^rgb\((\d+) (\d+) (\d+)\)$/.exec(colour);
  if (m) return `rgb(${m[1]} ${m[2]} ${m[3]} / ${a})`;
  return `rgb(${[1, 3, 5].map((i) => parseInt(colour.slice(i, i + 2), 16)).join(" ")} / ${a})`;
};
const text = (c, words, x, y, style, { size = 13, align = "left", weight = "" } = {}) => {
  const font = c.font;
  c.font = `${weight}${font.replace(/[\d.]+px/, `${size}px`)}`;
  c.textAlign = align;
  c.fillStyle = style;
  c.fillText(words, x, y);
  const wide = c.measureText(words).width;
  c.font = font;
  return wide;
};

/** Looking at the trap from the front, a little from above: places in mm to places in the scene. */
function eye({ yaw, pitch }, { x, y, w, h }, k) {
  const [a, b, p, q] = [cos(yaw), sin(yaw), cos(pitch), sin(pitch)];
  const [mx, my] = [x + w / 2, y + h / 2];
  return (u, v, z) => [mx + k * (u * a + v * b), my - k * (z * p - (u * b - v * a) * q)];
}

const PROFILE = [[0, 1], [0.15, 0.87], [0.3, 0.55], [0.45, 0.27], [0.6, 0.11], [0.8, 0.02], [1, 0]]; // of the way out from the middle
function beam(c, put, way, width, colour, alpha) {
  const [a, b] = [put(...way.map((v) => -v)), put(...way)];
  let [dx, dy] = [b[0] - a[0], b[1] - a[1]];
  const long = hypot(dx, dy);
  const across = min(max(long / width / 1.6 - 0.6, 0), 1); // 0 for a beam that comes towards the eye, which is a round glow
  if (across < 1) {
    const [x, y] = [(a[0] + b[0]) / 2, (a[1] + b[1]) / 2];
    const g = c.createRadialGradient(x, y, 0, x, y, width);
    for (const [at, s] of PROFILE) g.addColorStop(at, faint(colour, alpha * s * (1 - across)));
    disc(c, x, y, width, g);
  }
  if (!across) return;
  [dx, dy] = [dx / long, dy / long];
  const [mx, my] = [(a[0] + b[0]) / 2, (a[1] + b[1]) / 2];
  const g = c.createLinearGradient(mx + dy * width, my - dx * width, mx - dy * width, my + dx * width);
  for (const side of [-1, 1]) for (const [at, s] of side < 0 ? [...PROFILE].reverse() : PROFILE) g.addColorStop(0.5 + 0.5 * side * at, faint(colour, alpha * across * s));
  c.fillStyle = g;
  c.beginPath();
  [[a, 1], [b, 1], [b, -1], [a, -1]].forEach(([[x, y], s], i) => c[i ? "lineTo" : "moveTo"](x + s * dy * width, y - s * dx * width));
  c.closePath();
  c.fill();
}
/** Which way the light goes: small arrows that move in from both ends. */
function arrows(c, put, way, t, colour, alpha) {
  for (const end of [-1, 1]) {
    for (let i = 0; i < 2; i++) {
      const s = 0.98 - ((t * 0.16 + i / 2) % 1) * 0.55;
      const [x, y] = put(...way.map((v) => end * s * v));
      const [u, v] = put(...way.map((v) => end * (s - 0.05) * v));
      const long = hypot(u - x, v - y);
      if (long < 0.6) continue;
      const [dx, dy] = [(u - x) / long, (v - y) / long];
      const fade = alpha * min((0.98 - s) * 8, (s - 0.43) * 8, 1);
      if (fade <= 0.01) continue;
      polyline(c, [[x - 5 * dx - 5 * dy, y - 5 * dy + 5 * dx], [x, y], [x - 5 * dx + 5 * dy, y - 5 * dy - 5 * dx]], faint(colour, fade), 1.75);
    }
  }
}
/** The half of a coil that is in front, or behind, and the current in it, which goes round the other way in the other coil. */
function coil(c, put, side, front, { gradient }, dark, t, theme) {
  const { radius, off } = COILS;
  const wide = dark ? 2 : 2.5 + 5.5 * shareOf("gradient", max(gradient, FADERS.gradient.least));
  const ring = (a) => put(radius * cos(a), radius * sin(a), side * off);
  // Behind is what lies higher in a picture from above; the turn of the head makes no difference to a ring.
  const low = put(0, 0, side * off)[1];
  const all = Array.from({ length: 49 }, (_, i) => ring((i * 2 * PI) / 48));
  const runs = [];
  let run = null;
  for (const p of all) {
    if (p[1] >= low - 0.01 === front) (run ??= runs[runs.push([]) - 1]).push(p);
    else run = null;
  }
  for (const r of runs) if (r.length > 1) polyline(c, r, front ? theme.bar : theme.rule, wide);
  if (dark) return;
  for (let i = 0; i < 8; i++) {
    const p = ring(side * t * 0.7 + (i * PI) / 4);
    if (p[1] >= low - 0.01 === front) disc(c, ...p, max(wide / 4, 1), theme.paper);
  }
}

function scene(c, state, on) {
  const { frame, theme } = state;
  const { set, line, n, at, glow, held, turn, dark, since } = frame;
  const { scene: box, k } = on;
  const put = eye(turn, box, k);
  const colour = tint(line, theme);
  c.save();
  c.beginPath();
  c.rect(box.x, box.y, box.w, box.h);
  c.clip();
  for (const side of [1, -1]) coil(c, put, side, false, set, dark, since, theme);
  if (!dark) {
    const strong = (theme.light ? 0.3 : 0.34) * (0.12 + 0.88 * shareOf("power", max(set.power, FADERS.power.least)));
    const ways = [[EDGE + 2, 0, 0], [0, 0, EDGE + 2], [0, EDGE + 2, 0]];
    for (const way of ways) beam(c, put, way, 1.1 * set.waist * k, colour, strong);
    for (const way of ways) arrows(c, put, way, since, theme.strong, 0.25 + 0.55 * shareOf("power", max(set.power, FADERS.power.least)));
  }
  const tail = 0.035 * frame.pace; // ms
  for (let i = 0, p = 0; i < n; i++, p += 6) {
    const [x, y] = put(at[p], at[p + 1], at[p + 2]);
    const share = dark ? 0 : min(4 * glow[i], 1);
    const back = put(at[p] - tail * at[p + 3], at[p + 1] - tail * at[p + 4], at[p + 2] - tail * at[p + 5]);
    if (hypot(back[0] - x, back[1] - y) > 3) polyline(c, [back, [x, y]], held[i] === 2 ? theme.veil(0.5) : faint(colour, 0.2 + 0.5 * share), 1.25);
    if (share > 0.15 && !on.small) disc(c, x, y, 2.4 + 2.6 * share, faint(colour, 0.16));
    disc(c, x, y, on.small ? 1.1 : 1.5 + 0.5 * share, share > 0.5 ? theme.strong : faint(colour, 0.55 + 0.45 * share));
  }
  for (const side of [1, -1]) coil(c, put, side, true, set, dark, since, theme);
  c.restore();
}

/** How many mm the camera shows: a round number that the cloud fits in. */
const ZOOMS = [0.5, 1, 2, 5, 10];
export const zoomOf = ({ size }) => (size ? ZOOMS.find((z) => z >= 7 * max(...size)) ?? 10 : 10);
function camera(c, state, { x, y, s }, photo = false) {
  const { frame, theme } = state;
  const { n, at, glow, held, line, read, dark, turn } = frame;
  const wide = zoomOf(read);
  const put = eye(turn, { x, y, w: s, h: s }, s / wide);
  const colour = tint(line, theme);
  c.fillStyle = theme.sheer(photo ? 1 : 0.86);
  c.fillRect(x, y, s, s);
  c.save();
  c.beginPath();
  c.rect(x, y, s, s);
  c.clip();
  const r = min(max(0.011 * s, 1), 2.6);
  for (let i = 0, p = 0; i < n; i++, p += 6) {
    const [u, v] = put(at[p], at[p + 1], at[p + 2]);
    if (u < x - 8 || v < y - 8 || u > x + s + 8 || v > y + s + 8) continue;
    const share = dark ? 0.1 : min(4 * glow[i], 1);
    disc(c, u, v, 3 * r, faint(colour, 0.1 + 0.08 * share));
    disc(c, u, v, r, held[i] === 1 && share > 0.45 ? theme.strong : colour);
  }
  // A few of the photons that go out, each way as likely as any other.
  if (!dark && !photo && read.many) {
    const beat = floor(12 * frame.since);
    for (let j = 0; j < 9; j++) {
      const i = (beat * 131 + j * 977) % n;
      if (held[i] !== 1) continue;
      const [u, v] = put(at[6 * i], at[6 * i + 1], at[6 * i + 2]);
      const way = (beat * 2.399 + j * 1.7) % (2 * PI);
      const go = (0.05 + 0.3 * ((12 * frame.since) % 1)) * s;
      polyline(c, [[u + go * cos(way), v + go * sin(way)], [u + (go + 0.05 * s) * cos(way), v + (go + 0.05 * s) * sin(way)]], faint(colour, 0.6), 1);
    }
  }
  c.restore();
  c.strokeStyle = photo ? theme.ink : theme.rule;
  c.lineWidth = photo ? 2 : 1;
  c.strokeRect(x, y, s, s);
  // A scale of a fifth of the width.
  const bar = s / 5;
  polyline(c, [[x + 8, y + s - 8], [x + 8 + bar, y + s - 8]], theme.ink, 2);
  if (s > 74) text(c, `${Number((wide / 5).toFixed(1))} mm`, x + 8, y + s - 13, theme.ink, { size: 11 });
}

/** Every atom's place and speed along the beam that they come in, and where the light that pushes back or forward is on resonance. */
function speeds(c, state, on) {
  const { frame, theme } = state;
  const { set, line, n, at, glow, held, reach, dark, drift } = frame;
  const { speeds: { x, y, w, h }, k } = on;
  const most = line.top * line.slow; // m/s
  const [mx, my] = [x + w / 2, y + h / 2];
  const up = (v) => my - (v / most) * (h / 2);
  const colour = tint(line, theme);
  c.fillStyle = theme.well;
  c.fillRect(x, y, w, h);
  c.save();
  c.beginPath();
  c.rect(x, y, w, h);
  c.clip();
  polyline(c, [[x, my], [x + w, my]], theme.rule, 1);
  if (!dark) {
    // Along the middle the field shifts the line by half the gradient, so both bands lean the same way.
    const lean = (0.5 * frame.zeeman * line.slow);
    const wide = 0.5 * sqrt(1 + set.power) * line.slow;
    for (const way of [1, -1]) { // 1: the light that pushes back, against what comes from the left
      const mid = (s) => way * -set.detuning * line.slow - lean * s;
      const strong = 0.16 + 0.5 * (set.power / (1 + set.power));
      for (const [share, a] of [[2.2, 0.25], [1.3, 0.45], [0.6, 0.6]]) {
        c.beginPath();
        const edge = (s, side) => [mx + k * s, up(mid(s) + side * share * wide)];
        [edge(-EDGE - 1, 1), edge(EDGE + 1, 1), edge(EDGE + 1, -1), edge(-EDGE - 1, -1)].forEach((p, i) => c[i ? "lineTo" : "moveTo"](...p));
        c.closePath();
        c.fillStyle = faint(colour, a * strong * (theme.light ? 0.8 : 1));
        c.fill();
      }
      // The push of each band.
      for (const s of [-15, -6, 15]) {
        const [u, v] = [mx + k * s, up(mid(s))];
        if (v < y + 4 || v > y + h - 4 || abs(set.detuning) * line.slow * h < 9 * most) continue; // no room between the bands
        polyline(c, [[u, v - 5 * way], [u, v + 5 * way]], theme.veil(0.7), 1.5);
        polyline(c, [[u - 4, v + 1.5 * way], [u, v + 5.5 * way], [u + 4, v + 1.5 * way]], theme.veil(0.7), 1.5);
      }
    }
  }
  for (let i = 0, p = 0; i < n; i++, p += 6) {
    const share = dark ? 0 : min(4 * glow[i], 1);
    disc(c, mx + k * at[p], up(at[p + 3]), on.small ? 1.1 : 1.7, share > 0.4 || held[i] === 1 ? theme.strong : theme.soft);
  }
  c.restore();
  c.strokeStyle = theme.line;
  c.lineWidth = 1;
  c.strokeRect(x, y, w, h);
  if (reach > 0 && !dark) {
    const v = up(min(reach, 0.98 * most));
    c.beginPath();
    [[x, v], [x + 9, v - 5], [x + 9, v + 5]].forEach((p, i) => c[i ? "lineTo" : "moveTo"](...p));
    c.closePath();
    c.fillStyle = theme.strong;
    c.fill();
    if (!on.small) text(c, `stops up to ${reach.toFixed(0)} m/s`, x + 13, v + 4, theme.ink, { size: 11 });
  }
  if (!on.small) {
    text(c, `+${most.toFixed(0)} m/s`, x + w - 6, y + 13, theme.soft, { size: 11, align: "right" });
    text(c, `−${most.toFixed(0)}`, x + w - 6, y + h - 6, theme.soft, { size: 11, align: "right" });
    text(c, "speed to the right, for every place", x + 6, y + h - 6, theme.soft, { size: 11 });
  }
  if (!dark) {
    // The knob on the band that a hand pulls.
    const v = min(max(up(-set.detuning * line.slow - 0.5 * frame.zeeman * line.slow * 6), y + 10), y + h - 10);
    const u = mx + k * 6;
    if (state.hands) {
      disc(c, u, v, 9, theme.paper, theme.strong, 2);
      polyline(c, [[u - 3, v - 2], [u, v - 5.5], [u + 3, v - 2]], theme.strong, 1.5);
      polyline(c, [[u - 3, v + 2], [u, v + 5.5], [u + 3, v + 2]], theme.strong, 1.5);
    }
    if (set.detuning > 0) text(c, "Too blue: this light speeds atoms up", mx, y + 16, theme.ink, { align: "center", weight: "600 " });
    else if (abs(drift) > 0.8 && frame.game === "drift" && !frame.show) text(c, "The laser is drifting", mx, y + 16, theme.ink, { align: "center" });
  }
}

function sliders(c, { frame: { set }, theme }, on) {
  for (const { name, x, y, w, h } of on.bars) {
    const mid = x + w / 2;
    const share = min(max(shareOf(name, max(set[name], FADERS[name].least)), 0), 1);
    const at = y + h * (1 - share);
    text(c, FADERS[name].called, mid, y - 6, theme.ink, { align: "center", size: w < 50 ? 11 : 12 });
    polyline(c, [[mid, y], [mid, y + h]], theme.line, 5);
    polyline(c, [[mid, at], [mid, y + h]], theme.bar, 5);
    disc(c, mid, at, w < 50 ? 10 : 12, theme.paper, theme.strong, 2.5);
    text(c, name === "power" ? `${set[name] < 1 ? set[name].toFixed(2) : set[name].toFixed(1)}` : `${set[name].toFixed(0)}`, mid, y + h + 17, theme.soft, { align: "center", size: 11 });
  }
}

const warm = (v) => (v === null ? "–" : v < 995 ? `${v.toFixed(0)} µK` : `${(v / 1e3).toFixed(v < 9950 ? 1 : 0)} mK`);
export { warm };
/** What the round is about to do, the count and the points, over the scene. */
function board(c, state, on) {
  const { frame, theme } = state;
  const { phase, show, left, load, cool, read, line, points, game, since } = frame;
  const { x, y, w } = on.scene;
  const size = on.small ? 11 : 13;
  if (game !== "free") {
    const whole = load + cool;
    c.fillStyle = theme.trough;
    c.fillRect(x, y - 6, w, 3);
    c.fillStyle = theme.strong;
    if (phase !== "over") c.fillRect(x + w * (min(since, whole) / whole), y - 6, w * max(1 - since / whole, 0), 3);
    c.fillStyle = theme.ink;
    c.fillRect(x + w * (load / whole) - 1, y - 8, 2, 7);
    const words = phase === "over" ? "" : phase === "load" ? `Catch  ${left.toFixed(0)} s` : `Now cool  ${left.toFixed(0)} s`;
    text(c, words, x + 4, y + 14, theme.ink, { size, weight: phase === "cool" ? "600 " : "" });
  }
  // The count and the points stand beside the speeds where there is room, and otherwise over the scene.
  const aside = on.beside && on.speeds.h > 90;
  const from = aside ? on.camera.x : x + 4;
  const big = on.small ? 18 : aside ? 34 : 26;
  let down = aside ? on.speeds.y + big : y + (game === "free" ? 0 : on.small ? 14 : 18) + big - 2;
  const wide = text(c, String(read.many), from, down, theme.strong, { size: big, weight: "600 " });
  if (!on.small) text(c, read.many === 1 ? "atom held" : "atoms held", from + 7 + wide, down, theme.soft);
  if (read.kelvin && !on.small) {
    const ratio = read.kelvin / line.coldest;
    text(c, `${warm(read.kelvin)}, ${ratio < 9.95 ? ratio.toFixed(1) : ratio.toFixed(0)}× the limit`, from, (down += aside ? 24 : 18), theme.ink);
    if (game !== "free") text(c, `${points} points`, from, (down += aside ? 24 : 17), theme.ink, { weight: "600 ", size: aside ? 16 : 13 });
  }
  if (show && state.hands) call(c, theme, on.scene, "Press to play");
}
function call(c, theme, { x, y, w, h }, words) {
  const long = c.measureText(words).width * 1.25 + 34;
  c.fillStyle = theme.sheer(0.8);
  c.fillRect(x + w / 2 - long / 2, y + 0.8 * h - 20, long, 32);
  c.strokeStyle = theme.strong;
  c.lineWidth = 1.5;
  c.strokeRect(x + w / 2 - long / 2, y + 0.8 * h - 20, long, 32);
  text(c, words, x + w / 2, y + 0.8 * h + 2, theme.strong, { size: 16, align: "center" });
}

const STAR = Array.from({ length: 10 }, (_, i) => [sin((i * PI) / 5) * (i % 2 ? 0.42 : 1), -cos((i * PI) / 5) * (i % 2 ? 0.42 : 1)]);
function star(c, x, y, r, full, theme) {
  c.beginPath();
  STAR.forEach(([a, b], i) => c[i ? "lineTo" : "moveTo"](x + r * a, y + r * b));
  c.closePath();
  if (full) {
    c.fillStyle = theme.strong;
    c.fill();
  }
  c.strokeStyle = theme.strong;
  c.lineWidth = 1.5;
  c.stroke();
}
/** The photograph at the end, with what it is worth. */
function photograph(c, state, on) {
  const { frame, theme, w } = state;
  const { result, since, ended, show, line } = frame;
  const { scene: { x, y, w: wide, h: high }, speeds: low } = on;
  const tall = low.y + low.h - y;
  const s = min(0.62 * tall, 0.8 * wide, 300);
  const left = (on.beside ? x + wide / 2 : min(w / 2, x + wide / 2)) - s / 2;
  const top = y + max((tall - s - 92) / 2, 0);
  c.fillStyle = theme.sheer(0.93);
  c.fillRect(left - 14, top - 14, s + 28, s + 106);
  c.strokeStyle = theme.rule;
  c.lineWidth = 1;
  c.strokeRect(left - 14, top - 14, s + 28, s + 106);
  camera(c, { ...state, frame: { ...frame, read: { ...frame.read, size: result.size } } }, { x: left, y: top, s }, true);
  const flash = 1 - (since - ended) / 0.45;
  if (flash > 0 && !state.still) {
    c.fillStyle = theme.veil(0.9 * flash);
    c.fillRect(left, top, s, s);
  }
  const mid = left + s / 2;
  text(c, `${result.points} points`, mid, top + s + 28, theme.strong, { size: 22, align: "center", weight: "600 " });
  text(c, result.many > 2 ? `${result.many} atoms at ${warm(result.kelvin)}, ${(result.kelvin / line.coldest).toFixed(1)}× the limit` : "Hardly an atom in the picture", mid, top + s + 47, theme.ink, { size: 12, align: "center" });
  for (let i = 0; i < 3; i++) star(c, mid + (i - 1) * 24, top + s + 66, 9, i < result.stars, theme);
  if (!show && state.hands) text(c, "Press to play again", mid, top + s + 88, theme.soft, { size: 12, align: "center" });
}

export function draw(c, state) {
  const on = plan(state);
  scene(c, state, on);
  speeds(c, state, on);
  if (on.camera.s > 40) camera(c, state, on.camera);
  if (on.beside && on.camera.s > 120) {
    const { x, s, y } = on.camera;
    if (y + s + 20 < on.speeds.y) text(c, "The camera on the middle", x, y + s + 16, state.theme.soft, { size: 11 });
  }
  if (state.hands) sliders(c, state, on);
  board(c, state, on);
  if (state.frame.phase === "over" && state.frame.result) photograph(c, state, on);
}

/** How many atoms have been held over the last minute. */
export function chart(c, { frame: { history, load, cool }, theme, w, h }) {
  const top = max(10, ...history);
  const many = Number.isFinite(load) ? 5 * (load + cool) : 300;
  polyline(c, [[0, h - 1], [w, h - 1]], theme.rule, 1);
  if (Number.isFinite(load)) polyline(c, [[(load / (load + cool)) * w, 0], [(load / (load + cool)) * w, h]], theme.line, 1, [3, 4]);
  if (history.length > 1) polyline(c, history.map((v, i) => [(i / many) * w, h - 1 - (v / top) * (h - 6)]), theme.strong, 2);
}
