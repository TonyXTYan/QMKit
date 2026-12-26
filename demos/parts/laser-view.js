// The pictures of demos/laser.js: the bench with its parts and the tray under it, the gain against wavelength, the modes next to the one that lases, and a strip of the frequency in time. And what a
// hand can do there: put parts on and take them off, pull the far mirror along the rail, turn mirrors, and pull at the numbers of the two controllers.

import { axes, even, round as upTo } from "../kit/axes.js";
import { SANS, disc, layer, polyline, polylines, signed, stamps } from "../kit/draw.js";
import { C, isChip, littrow } from "./laser.js";
import { FIELD } from "./lasing.js";

const { PI, abs, cos, exp, floor, hypot, log, log10, max, min, round, sin, sqrt } = Math;
const clamp = (v, a, b) => min(max(v, a), b);
const TURN = 0.055; // radians that a mirror is drawn turned for each mrad
/** Lines of atoms that can be marked: vacuum wavelength in nm, and a name. */
export const MARKS = { rb: [780.241, "Rb"], he: [1083.331, "He"] };

/** The tray: a name for each part, the setting that it stands for, and its words. */
export const TRAY = [
  ["diode", "gain", "Diode"], ["coated", "gain", "Coated"], ["dfb", "gain", "DFB"], ["chip", "gain", "Gain chip"], ["ndyag", "gain", "Nd:YAG"], ["ybyag", "gain", "Yb:YAG"], ["tisa", "gain", "Ti:sapph."],
  ["lens", "lens", "Lens"], ["filter", "filter", "Filter"], ["coupler", "end", "Mirror"], ["eye", "end", "Cat’s eye"], ["grating", "end", "Grating"], ["back", "mirror", "Rear"],
  ["taper", "amp", "Taper"], ["fibre", "amp", "Yb fibre"],
];
/** Whether a part has a place on the bench with this gain. */
export const fits = (id, gain) => {
  const chip = isChip(gain);
  if (id === "lens" || id === "eye") return chip && gain !== "dfb";
  if (id === "back") return !chip;
  if (["filter", "coupler", "grating"].includes(id)) return gain !== "dfb";
  return true;
};
/** Why it has none, in a few words, or null. */
export const why = (id, gain) => (fits(id, gain) ? null : id === "back" ? "Only a crystal needs this one" : id === "lens" || id === "eye" ? (gain === "dfb" ? "This diode needs nothing outside" : "Only a chip needs this one") : "This diode has its own grating inside");
/** Whether it stands there. */
export const used = (id, p) => fits(id, p.gain) && (id === "lens" || id === "filter" ? p[id] === "on" : id === "back" ? p.mirror !== "none" : TRAY.find(([it]) => it === id)[1] === "gain" ? p.gain === id : p.end === id || p.amp === id);
/** The settings that put a part on the bench, or take it off again. */
export function putting(id, p, on = true) {
  if (id === "lens" || id === "filter") return { [id]: on ? "on" : "off" };
  if (id === "back") return { mirror: on ? (p.gain === "tisa" ? "curved" : "flat") : "none" };
  const [, setting] = TRAY.find(([it]) => it === id);
  if (setting === "gain") return on ? { gain: id } : {};
  return { [setting]: on ? id : "none" };
}

// --- where things are ------------------------------------------------------------------------------------------------------------
export function layout({ w, h, head = 0, room = 0, hands }) {
  const [top, bottom] = [head + 4, h - room - 6];
  const high = bottom - top;
  const slim = w < 640;
  const rows = slim ? 2 : 1;
  const tray = hands ? (slim ? 74 : 56) : 0;
  const deep = high > (hands ? 420 : 340); // room for a look inside the gain
  const bench = clamp((high - tray) * (deep ? 0.6 : slim ? 0.46 : 0.5), 96, 380);
  const under = top + bench + tray + (tray ? 8 : 4);
  const left = bottom - under;
  const n = w >= 820 ? 3 : 2;
  const gap = 10;
  const each = (w - 16 - gap * (n - 1)) / n;
  return { deep, bench: [8, top, w - 16, bench], tray: tray ? [8, top + bench + 4, w - 16, tray] : null, rows, slim, graphs: left > 60 ? Array.from({ length: n }, (_, i) => [8 + i * (each + gap), under, each, left]) : [] };
}
const SPAN = (gain) => (isChip(gain) ? [5, 200] : [20, 500]);
const along = (p) => { const [a, b] = SPAN(p.gain); return clamp(log(p.length / a) / log(b / a), 0, 1); };
/** Where each part of the bench stands: its middle and half its size. The gain chip has its cavity on the left, because its beam comes out at the back. */
export function stand(state) {
  const { params: p } = state;
  const { bench: [x, y, w, h], slim, deep } = layout(state);
  const at = (f) => x + f * w;
  const s = clamp((deep ? h * 0.7 : h) / 200, 0.55, 1.15) * (w < 480 ? 0.85 : 1);
  const mid = deep ? y + max(h * 0.27, 66 * s + 12) : y + h * (slim ? 0.44 : 0.47);
  const far = along(p);
  const out = { s, mid, mirrored: p.gain === "chip", rail: mid + 34 * s, places: {} };
  const put = (name, f, half = 14) => { out.places[name] = { x: at(f), y: mid, half: half * s }; };
  if (p.gain === "chip") {
    put("end", 0.27 - 0.2 * far);
    put("filter", 0.34);
    put("lens", 0.42);
    put("gain", 0.53, 30);
  } else if (isChip(p.gain)) {
    put("gain", 0.11, 22);
    put("lens", 0.22);
    put("filter", 0.31);
    put("end", 0.39 + 0.2 * far);
  } else {
    put("mirror", 0.09);
    put("gain", 0.21, 24);
    put("filter", 0.33);
    put("end", 0.41 + 0.2 * far);
  }
  // Behind a grating the useful beam is the one that it reflects like a mirror, sent on by a small mirror that is fixed to it.
  out.level = p.end === "grating" && p.gain !== "chip" && p.gain !== "dfb" ? mid - 44 * s : mid;
  put("amp", 0.76, 26);
  out.places.amp.y = out.level;
  return out;
}
/** The strip under the rail that looks inside the gain, as [x, y, w, h], or null if there is no room. */
function window_(state) {
  const { bench: [x, y, w, h], deep, slim } = layout(state);
  if (!deep) return null;
  const { rail } = stand(state);
  const [top, bottom] = [rail + (slim ? 24 : 40), y + h - (slim ? 22 : 26) - 12];
  return bottom - top > 44 ? [x, top, w, bottom - top] : null;
}
/** The boxes of the controllers under the gain, as { id: [x, y, w, h] }. */
function boxes(state) {
  const { params: p } = state;
  const { bench: [x, y, w, h], slim } = layout(state);
  const { places: { gain, amp } } = stand(state);
  const [bw, bh] = [slim ? 66 : 78, slim ? 22 : 26];
  const base = y + h - bh - 4;
  const out = {};
  const put = (id, mid) => { out[id] = [clamp(mid - bw / 2, x, x + w - bw), base, bw, bh]; };
  if (isChip(p.gain)) {
    const first = clamp(gain.x - bw / 2 - 3, x + bw / 2, x + w);
    put("current", first);
    put("temp", first + bw + 6);
  } else put("pump", gain.x);
  if (p.amp === "taper") put("drive", amp.x);
  if (p.amp === "fibre") put("feedin", amp.x);
  return out;
}
function cells(state) {
  const { tray, rows } = layout(state);
  if (!tray) return [];
  const [x, y, w, h] = tray;
  const per = Math.ceil(TRAY.length / rows);
  return TRAY.map(([id], i) => ({ id, at: [x + ((i % per) * w) / per, y + (floor(i / per) * h) / rows, w / per, h / rows] }));
}
const inside = ({ x, y }, [a, b, w, h], more = 0) => x >= a - more && x <= a + w + more && y >= b - more && y <= b + h + more;

// --- small things to draw ---------------------------------------------------------------------------------------------------------
function box(c, x, y, w, h, r, fill, edge, width = 1) {
  c.beginPath();
  c.arc(x + r, y + r, r, PI, 1.5 * PI);
  c.arc(x + w - r, y + r, r, 1.5 * PI, 2 * PI);
  c.arc(x + w - r, y + h - r, r, 0, 0.5 * PI);
  c.arc(x + r, y + h - r, r, 0.5 * PI, PI);
  c.closePath();
  if (fill) { c.fillStyle = fill; c.fill(); }
  if (edge) { c.strokeStyle = edge; c.lineWidth = width; c.stroke(); }
}
function shape(c, points, fill, edge, width = 1.4) {
  c.beginPath();
  points.forEach(([x, y], i) => c[i ? "lineTo" : "moveTo"](x, y));
  c.closePath();
  if (fill) { c.fillStyle = fill; c.fill(); }
  if (edge) { c.strokeStyle = edge; c.lineWidth = width; c.stroke(); }
}
/** A mirror's or lens's side, from (x, −r) to (x, r), bulging by b. */
const curveTo = (c, x, r, b) => c.quadraticCurveTo(x + 2 * b, 0, x, r);

/** One part, around (x, y). `turn` in radians, `way` −1 if it stands the other way round. */
function part(c, id, x, y, s, theme, { turn = 0, way = 1, flat = false, on = false } = {}) {
  c.save();
  c.translate(x, y);
  if (turn) c.rotate(turn);
  c.scale(way * s, s);
  c.lineJoin = "round";
  const [ink, soft, body] = [theme.ink, theme.soft, theme.plate];
  const [cool, light, green] = theme.apart;
  if (id === "diode" || id === "coated" || id === "dfb") {
    shape(c, [[-22, -15], [6, -15], [6, 15], [-22, 15]], body, soft);
    shape(c, [[6, -9], [16, -9], [16, 9], [6, 9]], theme.well, soft);
    shape(c, [[8, -2.2], [16, -2.2], [16, 2.2], [8, 2.2]], on ? light : theme.mid, null);
    if (id === "coated") polyline(c, [[17.5, -7], [17.5, 7]], cool, 2);
    if (id === "dfb") for (let k = 0; k < 5; k++) polyline(c, [[-17 + 4.4 * k, -6], [-17 + 4.4 * k, 6]], cool, 1.4);
    else { shape(c, [[-15, -5], [-6, 0], [-15, 5]], null, ink, 1.3); polyline(c, [[-6, -5], [-6, 5]], ink, 1.3); }
  } else if (id === "chip") {
    shape(c, [[-30, -8], [28, -8], [30, 8], [-30, 8]], body, soft);
    shape(c, [[-30, -1.8], [30, -1.8], [30, 1.8], [-30, 1.8]], on ? light : theme.mid, null);
    polyline(c, [[-31.5, -8], [-31.5, 8]], cool, 2);
    shape(c, [[-26, 8], [26, 8], [26, 14], [-26, 14]], theme.well, soft, 1);
  } else if (id === "ndyag" || id === "ybyag" || id === "tisa") {
    const wide = { ndyag: 22, ybyag: 9, tisa: 20 }[id];
    const lean = id === "tisa" ? 5 : 0;
    shape(c, [[-wide - lean, -11], [wide - lean, -11], [wide + lean, 11], [-wide + lean, 11]], theme.veil(0.13), ink, 1.4);
    if (on) { c.globalAlpha = 0.4; shape(c, [[-wide, -4], [wide, -4], [wide, 4], [-wide, 4]], green, null); c.globalAlpha = 1; }
  } else if (id === "lens") {
    c.beginPath();
    c.moveTo(0, -17);
    curveTo(c, 0, 17, 5);
    c.quadraticCurveTo(-10, 0, 0, -17);
    c.closePath();
    c.fillStyle = theme.veil(0.16);
    c.fill();
    c.strokeStyle = ink;
    c.lineWidth = 1.4;
    c.stroke();
  } else if (id === "filter") {
    c.rotate(0.12);
    shape(c, [[-2.5, -16], [2.5, -16], [2.5, 16], [-2.5, 16]], cool, null);
  } else if (id === "coupler" || id === "back" || id === "eye") {
    if (id === "eye") {
      c.save();
      c.translate(-11, 0);
      c.beginPath();
      c.moveTo(0, -13);
      curveTo(c, 0, 13, 4);
      c.quadraticCurveTo(-8, 0, 0, -13);
      c.closePath();
      c.strokeStyle = ink;
      c.lineWidth = 1.3;
      c.stroke();
      c.restore();
    }
    const bow = flat || id === "eye" ? 0 : 3.4;
    c.beginPath();
    c.moveTo(-bow, -17);
    c.quadraticCurveTo(bow, 0, -bow, 17);
    c.lineTo(6, 17);
    c.lineTo(6, -17);
    c.closePath();
    c.fillStyle = body;
    c.fill();
    c.strokeStyle = soft;
    c.lineWidth = 1;
    c.stroke();
    c.beginPath();
    c.moveTo(-bow, -17);
    c.quadraticCurveTo(bow, 0, -bow, 17);
    c.strokeStyle = theme.strong;
    c.lineWidth = 2.4;
    c.stroke();
  } else if (id === "grating") {
    const teeth = [];
    for (let k = 0; k < 9; k++) teeth.push([0, -18 + 4 * k], [-3.2, -15 + 4 * k]);
    shape(c, [...teeth, [0, 18], [8, 18], [8, -18]], body, theme.strong, 1.3);
  } else if (id === "taper") {
    shape(c, [[-22, -14], [22, -14], [22, 14], [-22, 14]], body, soft);
    shape(c, [[-20, -1.5], [-6, -1.5], [20, -8], [20, 8], [-6, 1.5], [-20, 1.5]], on ? light : theme.mid, null);
  } else if (id === "fibre") {
    for (const [dx, r] of [[-5, 12], [0, 12], [5, 12]]) disc(c, dx, -2, r, null, on ? light : ink, 1.6);
    polyline(c, [[-24, 11], [22, 11]], on ? light : ink, 1.8);
  }
  c.restore();
}

/** Light: a strip from (x0, y0) to (x1, y1), r0 and r1 wide to either side, with a bright middle. */
function beam(c, [x0, y0, r0], [x1, y1, r1], colour, alpha) {
  if (alpha <= 0.004) return;
  for (const [k, a] of [[1, 0.35], [0.55, 0.45], [0.2, 0.9]]) {
    c.globalAlpha = min(alpha * a, 1);
    shape(c, [[x0, y0 - r0 * k], [x1, y1 - r1 * k], [x1, y1 + r1 * k], [x0, y0 + r0 * k]], colour, null);
  }
  c.globalAlpha = 1;
}
/** How bright a power looks: by its logarithm, from a microwatt to ten watts. */
const bright = (watts) => (watts <= 0 ? 0 : clamp((log10(watts) + 6) / 7, 0.06, 1));
/** A part comes down onto its place and stops there. */
const drop = (age, still) => (still || age > 0.5 ? 0 : -46 * (1 - clamp(age / 0.35, 0, 1)) ** 2);

// --- the bench --------------------------------------------------------------------------------------------------------------------
export function draw(c, state) {
  const { params: p, theme, keep } = state;
  const { graphs } = layout(state);
  drawBench(c, state);
  drawInside(c, state);
  drawSocket(c, state);
  if (state.hands) {
    const on = TRAY.map(([id]) => (used(id, p) ? 1 : 0)).join("");
    const over = keep.near?.startsWith("tray") ? keep.near : "";
    layer(c, { at: around(cells(state).map((it) => it.at)), keep: (keep.tray ??= {}), key: `${p.gain} ${on} ${over}`, theme }, (on) => drawTray(on, state));
  }
  c.font = `12px ${SANS}`;
  const last = p.graph === "power" ? power : p.graph === "start" ? starting : strip;
  const which = graphs.length === 3 ? [curves, modes, last] : [curves, last];
  // Most of the graphs change only with the settings, or while the pump, the temperature or the piezo moves.
  const f = state.frame;
  const key = JSON.stringify([p, f.up, f.temp, f.swept, f.tune]);
  graphs.forEach((at, i) => {
    const graph = which[i];
    if (!graph) return;
    if (graph === strip) graph(c, state, at);
    else layer(c, { at, keep: ((keep.graphs ??= [])[i] ??= {}), key, theme }, (on) => graph(on, state, at));
  });
  // What a hand carries.
  const held = keep.held;
  if (held?.part && held.away) {
    part(c, held.part, held.x, held.y, 1, theme);
    const say = held.no ? held.no : !held.fresh && !onBench(state, held) ? "Let go to take it away" : null;
    if (say) {
      const wide = 6.6 * say.length + 16;
      const [bx, by] = [clamp(held.x - wide / 2, 4, max(state.w - wide - 4, 4)), held.y - 50];
      box(c, bx, by, wide, 22, 5, theme.plate, theme.soft, 1);
      label(c, theme, say, bx + wide / 2, by + 15, { align: "center" });
    }
  }
}
/** The rectangle around some others. */
function around(list) {
  const [x, y] = [min(...list.map((r) => r[0])), min(...list.map((r) => r[1]))];
  return [x, y, max(...list.map((r) => r[0] + r[2])) - x, max(...list.map((r) => r[1] + r[3])) - y];
}
const onBench = (state, at) => { const [x, y, w, h] = layout(state).bench; return inside(at, [x, y, w, h], 8); };
/** Where the part in the hand goes: its place, marked, and brighter once it is let go there. */
function drawSocket(c, state) {
  const { keep, theme, params: p } = state;
  const held = keep.held;
  if (!held?.part || !held.away || held.no) return;
  const { places, s, rail, mid } = stand({ ...state, params: held.fresh ? { ...p, ...putting(held.part, p) } : p });
  const at = places[nameOf(held.part)];
  if (!at) return;
  const over = onBench(state, held);
  const y = nameOf(held.part) === "amp" ? at.y : mid;
  const colour = over ? theme.apart[2] : theme.soft;
  c.globalAlpha = over ? 0.55 : 0.25;
  part(c, held.part, at.x, y, s, theme, { way: held.part === "back" || p.gain === "chip" ? -1 : 1 });
  c.globalAlpha = 1;
  const half = at.half + 8 * s;
  box(c, at.x - half, y - 24 * s, 2 * half, 48 * s, 6, null, colour, over ? 2 : 1.2);
  polyline(c, [[at.x, y + 24 * s], [at.x, rail]], colour, 1.2, [3, 3]);
}
function label(c, theme, words, x, y, { style = theme.ink, align = "left", font = `12px ${SANS}` } = {}) {
  c.font = font;
  c.textAlign = align;
  c.textBaseline = "alphabetic";
  c.fillStyle = style;
  c.fillText(words, x, y);
}
const say = (v) => (v >= 0.9995 ? `${+v.toPrecision(3)} W` : v >= 0.9995e-3 ? `${+(v * 1e3).toPrecision(3)} mW` : `${+(v * 1e6).toPrecision(2)} µW`);

function drawBench(c, state) {
  const { frame: f, params: p, theme, keep, still } = state;
  const { bench: [x, y, w, h], slim } = layout(state);
  const { places, s, mid, rail, level, mirrored } = stand(state);
  const chip = isChip(p.gain);
  const [cool, light, green] = theme.apart;
  const ages = Object.fromEntries(f.parts.map((it) => [it.name, it.age]));
  const has = (name) => name in ages && keep.held?.name !== name;
  const down = (name) => drop(ages[name] ?? 1, still);
  // The rail and its table.
  polyline(c, [[x, rail], [x + w, rail]], theme.rule, 2);
  polylines(c, Array.from({ length: 41 }, (_, k) => [[x + (k * w) / 40, rail], [x + (k * w) / 40, rail + (k % 5 ? 3 : 6)]]), theme.line, 1);
  for (const [name, at] of Object.entries(places)) {
    if (!has(name)) continue;
    polyline(c, [[at.x, at.y + 14 * s], [at.x, rail]], theme.rule, 2.5);
    shape(c, [[at.x - 9 * s, rail - 5 * s], [at.x + 9 * s, rail - 5 * s], [at.x + 9 * s, rail], [at.x - 9 * s, rail]], theme.mid, null);
  }

  const pumped = f.up > 0;
  const lasing = f.works;
  const g = places.gain;
  const way = mirrored ? -1 : 1;
  const face = g.x + way * (chip ? (mirrored ? 30 : 16) * s : 0); // where light leaves a chip towards the outer mirror
  const end = has("end") ? places.end : null;
  const wideAt = 8 * s;
  const glow = pumped ? 0.1 * f.up : 0;
  let from = face; // where the beam to the outside starts
  const open = !chip || mirrored || p.gain === "dfb" || has("lens"); // without a lens there is no beam to use
  if (chip) {
    const inner = lasing ? 0.35 + 0.5 * bright(f.power) : glow;
    if (p.gain === "dfb" || !has("lens")) {
      // Without a lens the light goes out in a cone.
      if (p.gain === "dfb" && lasing) beam(c, [face, mid, 2 * s], [x + w * 0.7, mid, 5 * s], light, inner);
      else beam(c, [face, mid, 1.5 * s], [face + way * 0.24 * w, mid, 40 * s], light, inner * 0.7);
      from = x + w * 0.7;
    } else {
      const lens = places.lens;
      beam(c, [face, mid, 1.5 * s], [lens.x, mid, wideAt], light, inner);
      const stop = end ? end.x : mirrored ? x : x + w * 0.7;
      const focus = p.end === "eye" && end;
      if (focus) {
        beam(c, [lens.x, mid, wideAt], [end.x - way * 11 * s, mid, wideAt], light, inner);
        beam(c, [end.x - way * 11 * s, mid, wideAt], [end.x, mid, 1.2 * s], light, inner);
      } else beam(c, [lens.x, mid, wideAt], [stop, mid, wideAt], light, inner);
      from = stop;
      if (end && pumped && abs(p.tilt) > 0.004) { // the way back, turned by twice the angle, drawn much larger than it is
        const off = clamp(2 * p.tilt * TURN * (end.x - lens.x) * (p.end === "eye" ? 0.08 : 1), -60 * s, 60 * s);
        polyline(c, [[end.x, mid], [lens.x, mid + way * off]], light, 1.4, [5, 4]);
      }
    }
  } else {
    // The pump comes in through the near mirror, and the beam between the mirrors has the shape that was worked out, much wider than it is.
    if (pumped) beam(c, [x, mid, 7 * s], [g.x, mid, 4 * s], green, 0.5 * f.up);
    if (f.mode && end && has("mirror")) {
      const m = places.mirror;
      const widest = max(f.mode.first, f.mode.second, f.mode.here);
      const waves = envelope(f, p);
      const slide = (9 * s) / widest; // points to a metre, sideways
      const at = waves.map(({ z, r, x: aside }) => [m.x + z * (end.x - m.x), mid - clamp(aside * slide, -26 * s, 26 * s), max(r * slide, 0.8)]);
      const inner = lasing ? 0.45 + 0.45 * bright(f.power) : 0.12 * f.up;
      for (const [k, a] of [[1, 0.35], [0.5, 0.6], [0.16, 0.95]]) {
        c.globalAlpha = min(1, inner * a);
        shape(c, [...at.map(([px, py, r]) => [px, py - r * k]), ...at.slice().reverse().map(([px, py, r]) => [px, py + r * k])], light, null);
      }
      c.globalAlpha = 1;
      from = end.x;
    } else if (pumped) { // it only glows
      for (const d of [-1, 1]) beam(c, [g.x, mid, 3 * s], [g.x + d * 0.12 * w, mid, 26 * s], light, 0.1 * f.up);
    }
  }
  // The beam that is used.
  const edge = x + w - 2;
  const amp = has("amp") ? places.amp : null;
  if (lasing) {
    const seed = bright(f.power);
    const start = mirrored ? g.x + 30 * s : from;
    const upTo_ = amp ? amp.x - 22 * s : edge;
    if (level !== mid && end) {
      beam(c, [end.x - 1, mid, 4 * s], [end.x - 1, level, 4 * s], light, seed);
      const m = [end.x, level];
      polyline(c, [[m[0] - 7 * s, m[1] + 7 * s], [m[0] + 7 * s, m[1] - 7 * s]], theme.strong, 3);
    }
    if (open) beam(c, [start, level, 5 * s], [upTo_, level, 5 * s], light, seed);
    if (amp && f.out > 0) beam(c, [amp.x + 22 * s, level, 6 * s], [edge, level, 7 * s], light, bright(f.out));
    if (mirrored && end && p.end === "grating") beam(c, [end.x, mid, 3 * s], [end.x, mid - 40 * s, 3 * s], light, 0.4 * bright(f.other));
    const words = `${f.lambda.toFixed(3)} nm`;
    label(c, theme, words, edge - 2, level - 14 * s, { align: "right", font: `600 ${slim ? 12 : 14}px ${SANS}`, style: theme.strong });
    label(c, theme, say(f.out), edge - 2, level + 22 * s + 4, { align: "right", font: `600 ${slim ? 12 : 14}px ${SANS}`, style: light });
  }
  // The parts.
  const on = f.up > 0;
  if (!chip && has("mirror")) part(c, "back", places.mirror.x, mid + down("mirror"), s, theme, { way: -1, turn: p.tilt1 * TURN, flat: p.mirror === "flat" });
  if (has("gain")) part(c, p.gain, g.x, mid + down("gain"), s, theme, { way: way, on });
  if (has("lens")) part(c, "lens", places.lens.x, mid + down("lens"), s, theme, {});
  if (has("filter")) part(c, "filter", places.filter.x, mid + down("filter"), s, theme, { way });
  if (end) {
    const angle = p.end === "grating" ? way * (littrow(p.tune * 1e-9, p.lines * 1000) || 0.7) : 0;
    part(c, p.end, end.x, mid + down("end"), s, theme, { way, turn: angle + p.tilt * TURN, flat: chip || p.curve2 >= 10000 });
  }
  if (amp) part(c, p.amp, amp.x, amp.y + down("amp"), s, theme, { on: lasing });
  // Knobs to turn the mirrors by.
  if (state.hands) {
    for (const { name, x: kx, y: ky } of knobs(state)) {
      if (!has(name)) continue;
      const [value, live] = [name === "end" ? p.tilt : p.tilt1, keep.held?.knob === name || keep.near === `knob ${name}`];
      disc(c, kx, ky, 8, live ? theme.plate : theme.well, live ? theme.strong : theme.soft, live ? 2 : 1.3);
      const a = -PI / 2 + value * 0.9;
      polyline(c, [[kx, ky], [kx + 7 * cos(a), ky + 7 * sin(a)]], theme.strong, 2);
    }
  }
  // The two controllers and the wires to them.
  for (const [id, [bx, by, bw, bh]] of Object.entries(boxes(state))) {
    const at = id === "drive" || id === "feedin" ? places.amp : g;
    if (id === "drive" || id === "feedin" ? !amp : !has("gain")) continue;
    polyline(c, [[bx + bw / 2, by], [at.x + (id === "temp" ? 6 : id === "current" ? -6 : 0) * s, rail - 4]], id === "temp" ? cool : theme.rule, 1.2);
    const live = keep.held?.box === id || keep.near === id;
    box(c, bx, by, bw, bh, 5, theme.well, live ? theme.strong : id === "temp" ? cool : theme.soft, live ? 1.8 : 1);
    const reads = { current: () => `${(p.current * f.up).toFixed(1)} mA`, temp: () => `${f.temp.toFixed(2)} °C`, pump: () => `${(p.pump * f.up).toFixed(2)} W`, drive: () => `${p.drive.toFixed(2)} A`, feedin: () => `${p.feedin.toFixed(1)} W` }[id]();
    label(c, theme, reads, bx + bw / 2, by + bh / 2 + 4, { align: "center", font: `${slim ? 11 : 12}px ${SANS}` });
  }
  if (end && !slim) label(c, theme, `${+p.length.toPrecision(3)} mm`, end.x, rail + 18, { align: "center", style: theme.soft });
}
/** A photon: a short wave that swings with its place, so that two at one place are in step. */
function packet(x, y, long, high, way) {
  const points = [];
  for (let i = 0; i <= 14; i++) {
    const u = i / 7 - 1;
    points.push([x + u * long, y - high * exp(-3 * u * u) * cos(3 * PI * u)]);
  }
  const tip = x + way * (long + 1);
  return [points, [[tip - way * 4, y - 3], [tip, y], [tip - way * 4, y + 3]]];
}
/** Inside the gain: atoms that the pump lifts, light that makes them fall, and mirrors that send it back. */
function drawInside(c, state) {
  const at = window_(state);
  const { frame: f, theme, params: p } = state;
  if (!at || !f.inside) return;
  const [x, y, w, h] = at;
  const { places } = stand(state);
  const { rail } = stand(state);
  const { slim } = layout(state);
  const [, light, green] = theme.apart;
  const it = f.inside;
  // From the gain on the bench down to the strip.
  const g = places.gain;
  if (!slim) {
    c.globalAlpha = 0.12;
    shape(c, [[g.x - g.half * 0.6, rail + 3], [g.x + g.half * 0.6, rail + 3], [x + w, y], [x, y]], theme.soft, null);
    c.globalAlpha = 1;
  }
  box(c, x, y, w, h, 6, theme.well, theme.line, 1);
  const X = (v) => x + v * w;
  const Y = (v) => y + 5 + v * (h - 10);
  const size = clamp(h / 24, 2.4, 4.6);
  cut(c, at, () => {
    c.globalAlpha = 0.07;
    shape(c, [[X(FIELD.from), y], [X(FIELD.to), y], [X(FIELD.to), y + h], [X(FIELD.from), y + h]], green, null);
    c.globalAlpha = 1;
    const [lifted, low] = [[], []];
    for (const [ax, ay, up, age, by] of it.atoms) {
      const [px, py] = [X(ax), Y(ay)];
      if (up) {
        if (age < 0.25) polyline(c, [[px, py + 16 * (1 - age / 0.25) + size], [px, py + size]], green, 1.4); // the pump
        lifted.push([px, py]);
      } else {
        if (by === 2 && age < 0.35) { // light made it fall
          c.globalAlpha = 1 - age / 0.35;
          disc(c, px, py, size + 14 * age * (size / 3), null, light, 1.6);
          c.globalAlpha = 1;
        }
        low.push([px, py]);
      }
    }
    const same = (name, half, key) => ({ half, key, keep: ((state.keep.stamps ??= {})[name] ??= {}), theme });
    stamps(c, lifted, same("lifted", [size + 1, size + 1], size), (on, px, py) => disc(on, px, py, size, green));
    stamps(c, low, same("low", [size + 1, size + 1], size), (on, px, py) => disc(on, px, py, size * 0.8, null, theme.mid, 1.2));
    for (const [sx, sy, dx, dy, age] of it.strays) {
      c.globalAlpha = 0.7 * (1 - age / 0.7);
      const [px, py] = [X(sx) + dx * age * 90, Y(sy) + dy * age * 90];
      polyline(c, [[px, py], [px + dx * 9, py + dy * 9]], light, 1.2);
    }
    c.globalAlpha = 1;
    const long = slim ? 9 : 13;
    c.globalAlpha = 0.88;
    const high = min(h * 0.06, 6);
    for (const way of [-1, 1]) {
      stamps(c, it.photons.filter((q) => q[2] === way).map(([px, py]) => [X(px), Y(py)]), same(`photon ${way}`, [long + 3, high + 3], `${long} ${high}`), (on, px, py) => polylines(on, packet(px, py, long, high, way), light, 1.5));
    }
    c.globalAlpha = 1;
    const dead = f.why === "unstable" || f.why === "blind";
    const [behind, before] = f.kind === "chip" ? [true, true] : [p.mirror !== "none" && !dead, p.end !== "none" && !dead];
    if (behind) shape(c, [[X(FIELD.back) - 5, y + 3], [X(FIELD.back), y + 3], [X(FIELD.back), y + h - 3], [X(FIELD.back) - 5, y + h - 3]], theme.strong, null);
    if (before) {
      c.globalAlpha = 0.55;
      shape(c, [[X(FIELD.front), y + 3], [X(FIELD.front) + 4, y + 3], [X(FIELD.front) + 4, y + h - 3], [X(FIELD.front), y + h - 3]], theme.strong, null);
      c.globalAlpha = 1;
    }
  });
  const words = w < 800 ? "Inside the gain, slowed down" : "Inside the gain, slowed down: a photon that passes a lifted atom makes it give another like itself";
  label(c, theme, words, x + 2, y - 6, { style: theme.soft, font: `${slim ? 11 : 12}px ${SANS}` });
  label(c, theme, slim ? `lifted ${it.lifted}, needed ${FIELD.needed}` : `lifted ${it.lifted}, threshold ${FIELD.needed}`, x + w - 2, y - 6, { align: "right", style: it.lifted >= FIELD.needed ? green : theme.soft, font: `${slim ? 11 : 12}px ${SANS}` });
}
/** Radius and sideways place of the beam between two mirrors, at even distances. */
function envelope(f, p) {
  const [a, b] = [f.mode.first, f.mode.second];
  const L = f.ray;
  const lambda = f.lambda * 1e-9;
  // A Gaussian beam with these radii at 0 and L: w² = w₀²(1 + (z − z₀)²/z_R²), from g₁ and g₂.
  const { g1, g2 } = f.mode;
  const d = g1 + g2 - 2 * g1 * g2;
  const flat = abs(d) < 1e-9;
  const zr = flat ? 1e9 : (L * sqrt(max(g1 * g2 * (1 - g1 * g2), 0))) / abs(d);
  const z0 = flat ? 0 : (L * g2 * (1 - g1)) / d;
  const w0 = sqrt((lambda * zr) / PI);
  return Array.from({ length: 25 }, (_, i) => {
    const z = i / 24;
    const r = flat ? a + (b - a) * z : w0 * hypot(1, (z * L - z0) / zr);
    return { z, r, x: f.off.first + (f.off.second - f.off.first) * z };
  });
}
function knobs(state) {
  const { places: { end, mirror }, s, mid } = stand(state);
  const y = mid - 32 * s - 4;
  const p = state.params;
  const out = [];
  if (p.gain !== "dfb" && p.end !== "none") out.push({ name: "end", x: end.x + (p.end === "grating" && p.gain !== "chip" ? 34 * s : 0), y: p.end === "grating" && p.gain !== "chip" ? mid : y });
  if (!isChip(p.gain) && p.mirror !== "none") out.push({ name: "mirror", x: mirror.x, y });
  return out;
}

function drawTray(c, state) {
  const { params: p, theme, keep } = state;
  const { slim } = layout(state);
  for (const { id, at: [x, y, w, h] } of cells(state)) {
    const [can, on] = [fits(id, p.gain), used(id, p)];
    const near = keep.near === `tray ${id}`;
    box(c, x + 1.5, y + 1, w - 3, h - 2, 5, on || (near && can) ? theme.well : null, on ? theme.strong : theme.line, on ? 1.4 : 1);
    c.globalAlpha = can ? 1 : 0.3;
    const named = !slim || w > 43;
    part(c, id, x + w / 2, y + (named ? h * 0.36 : h / 2), min((w - 12) / 62, (h - 16) / 36, 0.8), theme);
    if (named) label(c, theme, TRAY.find(([it]) => it === id)[2], x + w / 2, y + h - (slim ? 5 : 7), { align: "center", font: `${slim ? 9 : 11}px ${SANS}`, style: on ? theme.strong : theme.soft });
    c.globalAlpha = 1;
  }
}

// --- the graphs ------------------------------------------------------------------------------------------------------------------
/** The room for a graph's curves, with its title over it. */
function pane(c, theme, [x, y, w, h], title, left = 40) {
  c.font = `12px ${SANS}`;
  label(c, theme, title, x + 2, y + 12, { style: theme.soft });
  return [x + left, y + 20, w - left - 4, max(h - 20 - 34, 10)];
}
function cut(c, [x, y, w, h], f) {
  c.save();
  c.beginPath();
  c.moveTo(x, y);
  c.lineTo(x + w, y);
  c.lineTo(x + w, y + h);
  c.lineTo(x, y + h);
  c.closePath();
  c.clip();
  f();
  c.restore();
}
/** What gain there is and what lasing takes. */
function curves(c, { frame: f, params: p, theme }, at) {
  const [, light, green] = theme.apart;
  const frame = pane(c, theme, at, f.kind === "chip" ? "Gain, 1/cm" : "Gain in a round trip, %");
  const [x, y, w, h] = frame;
  const [from, to] = [f.wide[0][0], f.wide.at(-1)[0]];
  const needs = f.wide.map((r) => r[2]).filter((v) => v !== null);
  const [least, plain] = needs.length ? [min(...needs), needs[0]] : [0.5, 0.5];
  const top = upTo(max(least * 2.1, plain < 3 * least ? plain * 1.4 : 0, max(...f.wide.map((r) => r[1] ?? 0)) * 1.15, 0.1));
  const X = (l) => x + ((l - from) / (to - from)) * w;
  const Y = (v) => y + h - (v / top) * h;
  axes(c, theme, frame, { bottom: { at: X, ticks: even(from, to, 4), name: "Wavelength, nm" }, left: { at: Y, ticks: even(0, top, 4) } });
  cut(c, frame, () => {
    const gain = f.wide.filter((r) => r[1] !== null).map(([l, v]) => [X(l), Y(max(v, 0))]);
    if (gain.length) {
      c.globalAlpha = 0.18;
      shape(c, [[gain[0][0], Y(0)], ...gain, [gain.at(-1)[0], Y(0)]], green, null);
      c.globalAlpha = 1;
      polyline(c, gain, green, 2);
      polyline(c, f.wide.map(([l, , v]) => [X(l), Y(min(v, 3 * top))]), theme.strong, 1.8);
    }
    const mark = MARKS[p.aim];
    if (mark) polyline(c, [[X(mark[0]), y], [X(mark[0]), y + h]], theme.rule, 1, [3, 3]);
    if (f.works) {
      polyline(c, [[X(f.lambda), y], [X(f.lambda), y + h]], light, 2);
      disc(c, X(f.lambda), Y(needAt(f)), 4, light);
    }
  });
  c.font = `12px ${SANS}`;
  if (w > 150) {
    label(c, theme, "what lasing takes", x + 6, y + 14, { style: theme.strong });
    label(c, theme, "what there is", x + 6, y + 29, { style: green });
  }
}
const needAt = (f) => {
  const k = f.wide.findIndex((r) => r[0] >= f.lambda);
  const r = f.wide[max(k, 0)];
  return min(r[1] ?? 0, r[2] ?? 0) || 0;
};
const DEEP = 60; // dB
/** The modes on either side of the one that lases. */
function modes(c, { frame: f, params: p, theme }, at) {
  const light = theme.apart[1];
  const frame = pane(c, theme, at, "Modes, dB");
  const [x, y, w, h] = frame;
  const reach = max(f.spacing * 6, f.kind === "chip" && f.slowed < 1.01 ? (f.chipSpacing ?? 0) * 3 : 0) / 1e9;
  const X = (ghz) => x + w / 2 + (ghz / reach) * (w / 2);
  const Y = (db) => y + ((8 + db) / (DEEP + 8)) * h;
  axes(c, theme, frame, { bottom: { at: X, ticks: even(-reach, reach, 5), name: "Distance from the laser line, GHz" }, left: { at: (v) => Y(-v), ticks: [-60, -40, -20, 0].map((v) => [v, v ? `−${-v}` : "0"]) } });
  if (!f.works) return label(c, theme, "no line yet", x + w / 2, y + h / 2, { align: "center", style: theme.soft });
  cut(c, frame, () => {
    for (const [d, share] of f.lines) {
      const px = X(d / 1e9);
      polyline(c, [[px, y + h], [px, share > 10 ** (-DEEP / 10) ? Y(-10 * log10(share)) : y + h - 5]], share > 0 ? theme.ink : theme.rule, 1.5);
    }
    const mark = MARKS[p.aim];
    if (mark) {
      const ghz = (C / (mark[0] * 1e-9) - f.nu) / 1e9;
      if (abs(ghz) < reach) {
        polyline(c, [[X(ghz), y], [X(ghz), y + h]], theme.apart[0], 1.6, [4, 3]);
        label(c, theme, mark[1], X(ghz) + (ghz > 0.8 * reach ? -5 : 5), y + 13, { align: ghz > 0.8 * reach ? "right" : "left", style: theme.apart[0] });
      }
    }
    polyline(c, [[X(0), y + h], [X(0), Y(0)]], light, 3);
    disc(c, X(0), Y(0), 3.5, light);
  });
}
/** The frequency on a strip of paper that runs to the left. */
function strip(c, { frame: f, params: p, theme, t }, at) {
  const mark = MARKS[p.aim];
  const seen = f.trace.filter(([, nu]) => nu !== null);
  const [last] = [seen.at(-1)?.[1] ?? f.nu];
  const line = mark ? C / (mark[0] * 1e-9) : 0;
  const near = mark && abs(line - last) < max(40 * f.spacing, 400e9);
  const zero = near ? line : seen.length ? round(seen[0][1] / 1e9) * 1e9 : last;
  const frame = pane(c, theme, at, near ? `Frequency, GHz from ${mark[1]}` : "Frequency, GHz from the first", 44);
  const [x, y, w, h] = frame;
  const all = seen.filter(([time]) => time > t - 5).map(([, nu]) => (nu - zero) / 1e9);
  let [lo, hi] = all.length ? [min(...all), max(...all)] : [-1, 1];
  const least = (1.6 * min(f.spacing, 60e9)) / 1e9;
  const mid = (lo + hi) / 2;
  const half = max((hi - lo) * 0.6, least);
  [lo, hi] = [mid - half, mid + half];
  const long = 12;
  const X = (time) => x + w - ((t - time) / long) * w;
  const Y = (v) => y + h - ((v - lo) / (hi - lo)) * h;
  axes(c, theme, frame, { bottom: { at: (v) => x + w + (v / long) * w, ticks: [-12, -9, -6, -3, 0].map((v) => [v, v ? `−${-v}` : "now"]), name: "Time, s" }, left: { at: Y, ticks: even(lo, hi, 4) } });
  cut(c, frame, () => {
    if (near && line) polyline(c, [[x, Y(0)], [x + w, Y(0)]], theme.apart[0], 1.4, [4, 3]);
    let run = [];
    let before = null;
    const flush = () => { if (run.length > 1) polyline(c, run, theme.apart[1], 2); run = []; };
    for (const [time, nu, , gap] of f.trace) {
      if (nu === null) { flush(); before = null; continue; }
      const jumped = before !== null && abs(nu - before) > 0.4 * gap;
      const here = [X(time), Y((nu - zero) / 1e9)];
      if (jumped) {
        const from = run.at(-1);
        flush();
        if (from) polyline(c, [from, here], theme.soft, 1, [2, 3]);
      }
      run.push(here);
      before = nu;
    }
    flush();
  });
  if (!seen.length) label(c, theme, "no light yet", x + w / 2, y + h / 2, { align: "center", style: theme.soft });
}
/** Power against current or pump light. */
function power(c, { frame: f, theme }, at) {
  if (!f.curve) return;
  const most = max(...f.curve.points.map(([, v]) => v), 1e-9);
  const [unit, words] = most >= 1 ? [1, "W"] : most >= 1e-3 ? [1e-3, "mW"] : [1e-6, "µW"];
  const frame = pane(c, theme, at, `Power, ${words}`, 40);
  const [x, y, w, h] = frame;
  const top = upTo((most * 1.05) / unit);
  const X = (v) => x + (v / f.curve.to) * w;
  const Y = (v) => y + h - (v / unit / top) * h;
  axes(c, theme, frame, { bottom: { at: X, ticks: even(0, f.curve.to, 4), name: f.kind === "chip" ? "Current, mA" : "Pump light, W" }, left: { at: (v) => Y(v * unit), ticks: even(0, top, 4) } });
  cut(c, frame, () => {
    polyline(c, f.curve.points.map(([a, b]) => [X(a), Y(b)]), theme.strong, 2);
  });
  disc(c, X(f.curve.mark), Y(min(f.curve.power, top * unit)), 4.5, theme.apart[1]);
}
/** The light just after the pump came on. */
function starting(c, { frame: f, theme }, at) {
  const span = f.start?.at(-1)[0] ?? 1e-6;
  const [unit, words] = span > 2e-3 ? [1e-3, "ms"] : span > 2e-6 ? [1e-6, "µs"] : [1e-9, "ns"];
  const frame = pane(c, theme, at, "Light, against where it settles", 40);
  const [x, y, w, h] = frame;
  const top = upTo(f.start ? max(...f.start.map(([, s]) => s)) * 1.05 : 2);
  const X = (v) => x + (v / (span / unit)) * w;
  const Y = (v) => y + h - (v / top) * h;
  axes(c, theme, frame, { bottom: { at: X, ticks: even(0, span / unit, 4), name: `Time, ${words}` }, left: { at: Y, ticks: even(0, top, 4) } });
  if (!f.start) return label(c, theme, "it has to lase first", x + w / 2, y + h / 2, { align: "center", style: theme.soft });
  cut(c, frame, () => {
    polyline(c, [[x, Y(1)], [x + w, Y(1)]], theme.rule, 1, [3, 3]);
    polyline(c, f.start.map(([t, s]) => [X(t / unit), Y(s)]), theme.apart[1], 1.8);
  });
}
export function chart(c, state) {
  const { frame: f, w, h } = state;
  c.font = `12px ${SANS}`;
  const at = [0, 0, w, h];
  if (f.curve) return power(c, state, at);
  if (state.params.graph === "start") return starting(c, state, at);
  return strip(c, state, at);
}

// --- a hand ----------------------------------------------------------------------------------------------------------------------
const NUMBERS = { current: [0.25, 1], temp: [0.05, 2], pump: [0.05, 2], drive: [0.01, 2], feedin: [0.1, 1] };
const nameOf = (id) => ({ lens: "lens", filter: "filter", back: "mirror", taper: "amp", fibre: "amp" })[id] ?? (["coupler", "eye", "grating"].includes(id) ? "end" : "gain");
const partOn = (name, p) => ({ gain: p.gain, lens: "lens", filter: "filter", mirror: "back", end: p.end, amp: p.amp })[name];
/** What is under a point. */
export function under(state, at) {
  const { params: p, frame: f } = state;
  const reach = at.touch ? 9 : 3;
  for (const k of knobs(state)) if (hypot(at.x - k.x, at.y - k.y) < 9 + reach) return { knob: k.name };
  for (const [id, r] of Object.entries(boxes(state))) if (inside(at, r, reach)) return { box: id };
  const { places, s } = stand(state);
  for (const { name } of f.parts) {
    const it = places[name];
    if (it && abs(at.x - it.x) < it.half + reach && abs(at.y - it.y) < 20 * s + reach) return { name, part: partOn(name, p) };
  }
  for (const { id, at: r } of cells(state)) if (inside(at, r)) return { tray: id };
  return null;
}
const settle = (v, digits) => +v.toFixed(digits);

export const hand = {
  scroll: "free",
  cursor: "default",
  down(at, state) {
    const it = under(state, at);
    if (!it) return false;
    const { params: p, keep } = state;
    const part = it.tray ?? it.part;
    keep.held = {
      ...it, part, fresh: Boolean(it.tray), no: it.tray ? why(it.tray, p.gain) : null, from: at, x: at.x, y: at.y, away: false, moved: false,
      start: it.knob ? (it.knob === "end" ? p.tilt : p.tilt1) : it.box ? p[it.box] : p.length,
    };
    keep.held.on = it.name ?? null;
    keep.held.name = null; // it stays drawn in its place until it is pulled off
    return true;
  },
  move(at, state, view) {
    const { params: p, keep } = state;
    const it = keep.held;
    if (!it) return;
    const [dx, dy] = [at.x - it.from.x, at.y - it.from.y];
    [it.x, it.y] = [at.x, at.y];
    if (hypot(dx, dy) > 4) it.moved = true;
    if (it.knob) view.set({ [it.knob === "end" ? "tilt" : "tilt1"]: settle((it.start + (abs(dx) > abs(dy) ? dx : -dy) * 0.005), 3) });
    else if (it.box) {
      const [step, digits] = NUMBERS[it.box];
      view.set({ [it.box]: settle(max(it.start + (abs(dy) > abs(dx) ? -dy : dx) * step, 0), digits) });
    } else if (it.fresh) it.away = it.moved;
    else if (it.on === "end" && abs(dy) <= 26 && onBench(state, at)) { // along the rail: the length
      Object.assign(it, { away: false, name: null });
      const { bench: [, , w] } = layout(state);
      const [a, b] = SPAN(p.gain);
      const way = p.gain === "chip" ? -1 : 1;
      if (it.moved) view.set({ length: settle(clamp(it.start * (b / a) ** ((way * dx) / (0.2 * w)), a, b), 1) });
    } else if (it.moved) Object.assign(it, { away: true, name: it.on }); // it goes with the hand
  },
  up(at, state, view) {
    const { params: p, keep } = state;
    const it = keep.held;
    keep.held = null;
    if (!it || it.knob || it.box) return;
    const there = onBench(state, at);
    if (it.fresh) {
      if (it.no) return;
      const on = used(it.part, p);
      if (it.moved) { if (there) view.set(putting(it.part, p)); }
      else if (!on || nameOf(it.part) !== "gain") view.set(putting(it.part, p, !on));
    } else if (it.away && !there && it.on !== "gain") view.set(putting(it.part, p, false));
  },
  cancel(at, { keep }) { keep.held = null; },
  over(at, state) {
    const it = under(state, at);
    state.keep.near = !it ? null : it.knob ? `knob ${it.knob}` : it.box ?? (it.tray ? `tray ${it.tray}` : it.name);
  },
  leave(at, { keep }) { if (keep) keep.near = null; },
  key(name, { params: p }, view) {
    const far = p.gain !== "dfb" && p.end !== "none";
    if (!far) return false;
    if (name === "ArrowLeft" || name === "ArrowRight") view.set({ piezo: settle(p.piezo + (name === "ArrowRight" ? 0.01 : -0.01), 3) });
    else if (name === "ArrowUp" || name === "ArrowDown") view.set({ tilt: settle(p.tilt + (name === "ArrowUp" ? 0.01 : -0.01), 3) });
    else return false;
  },
};
