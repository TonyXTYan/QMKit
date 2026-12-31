// The pictures of demos/laser.js: the bench with its parts and the tray under it, the gain against wavelength, the modes next to the one that lases, and a strip of the frequency in time. And what a
// hand can do there: put parts on and take them off, pull the far mirror along the rail, turn mirrors, and pull at the numbers of the two controllers.

import { axes, even, round as upTo } from "../kit/axes.js";
import { SANS, disc, layer, polyline, polylines, signed, stamps } from "../kit/draw.js";
import { C, isChip, littrow } from "./laser.js";
import { FIELD } from "./lasing.js";

const { PI, abs, cos, cosh, exp, floor, hypot, log, log10, max, min, round, sin, sqrt } = Math;
const clamp = (v, a, b) => min(max(v, a), b);
const TURN = 0.055; // radians that a mirror is drawn turned for each mrad
/** Lines of atoms that can be marked: vacuum wavelength in nm, and a name. */
export const MARKS = { rb: [780.241, "Rb"], he: [1083.331, "He"] };

/** The tray: a name for each part, the setting that it stands for, and its words. */
export const TRAY = [
  ["diode", "gain", "Diode"], ["coated", "gain", "Coated"], ["dfb", "gain", "DFB"], ["chip", "gain", "Gain chip"], ["ndyag", "gain", "Nd:YAG"], ["ybyag", "gain", "Yb:YAG"], ["tisa", "gain", "Ti:sapph."],
  ["lens", "lens", "Lens"], ["filter", "filter", "Filter"], ["coupler", "end", "Mirror"], ["eye", "end", "Cat’s eye"], ["grating", "end", "Grating"], ["back", "mirror", "Rear"],
  ["gate", "pulse", "Q-switch"], ["locker", "pulse", "Locker"],
  ["taper", "amp", "Taper"], ["fibre", "amp", "Yb fibre"], ["octave", "amp", "Octave"], ["ktp", "double", "KTP ×2"], ["mgln", "double", "LN ×2"],
];
/** Whether a part has a place on the bench with this gain. */
export const fits = (id, gain) => {
  const chip = isChip(gain);
  if (id === "lens" || id === "eye") return chip && gain !== "dfb";
  if (id === "back" || id === "gate" || id === "locker" || id === "octave") return !chip;
  if (["filter", "coupler", "grating"].includes(id)) return gain !== "dfb";
  if (id === "ktp" || id === "mgln") return !["diode", "coated", "dfb"].includes(gain);
  return true;
};
/** Why it has none, in a few words, or null. */
export const why = (id, gain) => (fits(id, gain) ? null : id === "ktp" || id === "mgln" ? "At 390 nm its numbers end" : ["back", "gate", "locker", "octave"].includes(id) ? "Only for a crystal between two mirrors" : id === "lens" || id === "eye" ? (gain === "dfb" ? "This diode needs nothing outside" : "Only a chip needs this one") : "This diode has its own grating inside");
/** Whether it stands there. */
export const used = (id, p) => fits(id, p.gain) && (id === "lens" || id === "filter" ? p[id] === "on" : id === "back" ? p.mirror !== "none" : TRAY.find(([it]) => it === id)[1] === "gain" ? p.gain === id : p.end === id || p.amp === id || p.pulse === id || p.double === id);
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
  const rows = w < 480 ? 3 : w < 960 ? 2 : 1;
  const tray = hands ? (rows > 1 ? 37 * rows : 56) : 0;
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
    put("filter", 0.3);
    put("pulse", 0.365);
    put("end", 0.43 + 0.19 * far);
  }
  // Behind a grating the useful beam is the one that it reflects like a mirror, sent on by a small mirror that is fixed to it.
  out.level = p.end === "grating" && p.gain !== "chip" && p.gain !== "dfb" ? mid - 44 * s : mid;
  const green = p.double !== "none" && fits(p.double, p.gain);
  put("amp", green ? 0.71 : 0.76, 26);
  put("double", 0.83, 20);
  out.places.amp.y = out.places.double.y = out.level;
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
  const { places: { gain, amp, double } } = stand(state);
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
  if (p.double !== "none" && fits(p.double, p.gain)) put("oven", max(double.x, p.amp === "none" ? 0 : amp.x + bw + 6));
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
export function box(c, x, y, w, h, r, fill, edge, width = 1) {
  c.beginPath();
  c.arc(x + r, y + r, r, PI, 1.5 * PI);
  c.arc(x + w - r, y + r, r, 1.5 * PI, 2 * PI);
  c.arc(x + w - r, y + h - r, r, 0, 0.5 * PI);
  c.arc(x + r, y + h - r, r, 0.5 * PI, PI);
  c.closePath();
  if (fill) { c.fillStyle = fill; c.fill(); }
  if (edge) { c.strokeStyle = edge; c.lineWidth = width; c.stroke(); }
}
export function shape(c, points, fill, edge, width = 1.4) {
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
  const [cool, light] = theme.apart;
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
    if (on) { c.globalAlpha = 0.4; shape(c, [[-wide, -4], [wide, -4], [wide, 4], [-wide, 4]], cool, null); c.globalAlpha = 1; }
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
  } else if (id === "gate") { // a cell between two plates, with the sound or the field that shuts it
    shape(c, [[-9, -13], [9, -13], [9, 13], [-9, 13]], theme.veil(0.13), ink, 1.3);
    shape(c, [[-9, -17], [9, -17], [9, -13], [-9, -13]], on ? theme.well : cool, soft, 1);
    shape(c, [[-9, 13], [9, 13], [9, 17], [-9, 17]], on ? theme.well : cool, soft, 1);
    if (!on) polyline(c, [[-6, -9], [6, 9]], cool, 2), polyline(c, [[-6, 9], [6, -9]], cool, 2);
  } else if (id === "locker") { // a slit that lets through what is narrow and strong
    shape(c, [[-3, -17], [3, -17], [3, -5], [-3, -5]], body, soft, 1.2);
    shape(c, [[-3, 5], [3, 5], [3, 17], [-3, 17]], body, soft, 1.2);
    polyline(c, Array.from({ length: 15 }, (_, i) => { const u = i / 7 - 1; return [u * 11, 3.5 - 8 * exp(-9 * u * u)]; }), light, 1.6);
  } else if (id === "ktp" || id === "mgln") { // stripes that point up and down in turn
    const n = id === "ktp" ? 8 : 6;
    for (let k = 0; k < n; k++) shape(c, [[-18 + (36 * k) / n, -9], [-18 + (36 * (k + 1)) / n, -9], [-18 + (36 * (k + 1)) / n, 9], [-18 + (36 * k) / n, 9]], k % 2 ? theme.veil(0.3) : theme.veil(0.08), null);
    shape(c, [[-18, -9], [18, -9], [18, 9], [-18, 9]], null, ink, 1.4);
  } else if (id === "octave") {
    for (const [dx, colour] of [[-7, theme.apart[3] ?? cool], [0, light], [7, cool]]) disc(c, dx, -2, 10, null, colour, 1.8);
    polyline(c, [[-24, 11], [22, 11]], ink, 1.8);
  } else if (id === "taper") {
    shape(c, [[-22, -14], [22, -14], [22, 14], [-22, 14]], body, soft);
    shape(c, [[-20, -1.5], [-6, -1.5], [20, -8], [20, 8], [-6, 1.5], [-20, 1.5]], on ? light : theme.mid, null);
  } else if (id === "fibre") {
    for (const [dx, r] of [[-5, 12], [0, 12], [5, 12]]) disc(c, dx, -2, r, null, on ? light : ink, 1.6);
    polyline(c, [[-24, 11], [22, 11]], on ? light : ink, 1.8);
  }
  c.restore();
}

let shine = null; // where the light of the picture that is being drawn goes a second time, to be brighter than white: kit/glow.js
/** Light: a strip from (x0, y0) to (x1, y1), r0 and r1 wide to either side, with a bright middle. */
function beam(c, [x0, y0, r0], [x1, y1, r1], colour, alpha) {
  if (alpha <= 0.004) return;
  if (shine && c !== shine) beam(shine, [x0, y0, r0], [x1, y1, r1], colour, alpha);
  for (const [k, a] of [[1, 0.35], [0.55, 0.45], [0.2, 0.9]]) {
    c.globalAlpha = min(alpha * a, 1);
    shape(c, [[x0, y0 - r0 * k], [x1, y1 - r1 * k], [x1, y1 + r1 * k], [x0, y0 + r0 * k]], colour, null);
  }
  c.globalAlpha = 1;
}
/** How bright a power looks: by its logarithm, from a microwatt to ten watts. */
const bright = (watts) => (watts <= 0 ? 0 : clamp((log10(watts) + 6) / 7, 0.06, 1));
const PULSE_TURN = 2; // s, for a pulse to go there and back
/** How bright a Q-switched laser is drawn: a flash after its gate has opened. */
const gateOpen = (f) => { const u = (f.flash ?? -1) - 0.5; return u < 0 ? 0 : exp(-u / 0.5) * min(u / 0.1, 1); };
/** A short pulse in the beam. */
function blob(c, x, y, long, high, colour, alpha) {
  if (shine && c !== shine) blob(shine, x, y, long, high, colour, alpha);
  for (const [k, a] of [[1, 0.25], [0.65, 0.4], [0.32, 1]]) {
    c.globalAlpha = alpha * a;
    const points = Array.from({ length: 20 }, (_, i) => [x + long * k * cos((i * PI) / 10), y + high * k * sin((i * PI) / 10)]);
    shape(c, points, k === 0.32 ? colour : colour, null);
  }
  c.globalAlpha = 1;
}
/** A part comes down onto its place and stops there. */
const drop = (age, still) => (still || age > 0.5 ? 0 : -46 * (1 - clamp(age / 0.35, 0, 1)) ** 2);

// --- the bench --------------------------------------------------------------------------------------------------------------------
export function draw(c, state) {
  const { params: p, theme, keep } = state;
  const { graphs } = layout(state);
  shine = state.glow ?? null;
  drawBench(c, state);
  drawInside(c, state);
  shine = null;
  drawSocket(c, state);
  if (state.hands) {
    const on = TRAY.map(([id]) => (used(id, p) ? 1 : 0)).join("");
    const over = keep.near?.startsWith("tray") ? keep.near : "";
    layer(c, { at: around(cells(state).map((it) => it.at)), keep: (keep.tray ??= {}), key: `${p.gain} ${on} ${over}`, theme }, (on) => drawTray(on, state));
  }
  c.font = `12px ${SANS}`;
  const last = GRAPHS[state.frame.graph] ?? strip;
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
  const y = ["amp", "double"].includes(nameOf(held.part)) ? at.y : mid;
  const colour = over ? theme.apart[2] : theme.soft;
  c.globalAlpha = over ? 0.55 : 0.25;
  part(c, held.part, at.x, y, s, theme, { way: held.part === "back" || p.gain === "chip" ? -1 : 1 });
  c.globalAlpha = 1;
  const half = at.half + 8 * s;
  box(c, at.x - half, y - 24 * s, 2 * half, 48 * s, 6, null, colour, over ? 2 : 1.2);
  polyline(c, [[at.x, y + 24 * s], [at.x, rail]], colour, 1.2, [3, 3]);
}
export function label(c, theme, words, x, y, { style = theme.ink, align = "left", font = `12px ${SANS}` } = {}) {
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
  const [cool, light, greenLight] = theme.apart;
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
    if (pumped) beam(c, [x, mid, 7 * s], [g.x, mid, 4 * s], cool, 0.5 * f.up);
    if (f.mode && end && has("mirror")) {
      const m = places.mirror;
      const widest = max(f.mode.first, f.mode.second, f.mode.here);
      const waves = envelope(f, p);
      const slide = (9 * s) / widest; // points to a metre, sideways
      const at = waves.map(({ z, r, x: aside }) => [m.x + z * (end.x - m.x), mid - clamp(aside * slide, -26 * s, 26 * s), max(r * slide, 0.8)]);
      const train = f.pulse?.works && !still ? f.pulse : null;
      const inner = train ? (train.kind === "gate" ? 0.06 + 0.94 * gateOpen(f) : 0.1) : lasing ? 0.45 + 0.45 * bright(f.power) : 0.12 * f.up;
      for (const [k, a] of [[1, 0.35], [0.5, 0.6], [0.16, 0.95]]) {
        c.globalAlpha = min(1, inner * a);
        shape(c, [...at.map(([px, py, r]) => [px, py - r * k]), ...at.slice().reverse().map(([px, py, r]) => [px, py + r * k])], light, null);
      }
      c.globalAlpha = 1;
      if (train?.kind === "lock") { // one pulse on its way, there and back every two seconds
        const turn = (state.t / PULSE_TURN) % 1;
        blob(c, m.x + (turn < 0.5 ? 2 * turn : 2 - 2 * turn) * (end.x - m.x), mid, 9 * s, 9 * s, light, 1);
      }
      from = end.x;
    } else if (pumped) { // it only glows
      for (const d of [-1, 1]) beam(c, [g.x, mid, 3 * s], [g.x + d * 0.12 * w, mid, 26 * s], light, 0.1 * f.up);
    }
  }
  // The beam that is used.
  const edge = x + w - 2;
  const amp = has("amp") ? places.amp : null;
  if (lasing) {
    const train = f.pulse?.works && !still ? f.pulse : null;
    const seed = train ? (train.kind === "gate" ? gateOpen(f) : 0.12) : bright(f.power);
    const start = mirrored ? g.x + 30 * s : from;
    const crystal = has("double") ? places.double : null;
    const last = crystal ? crystal.x - 18 * s : edge;
    const upTo_ = amp ? amp.x - 22 * s : last;
    if (level !== mid && end) {
      beam(c, [end.x - 1, mid, 4 * s], [end.x - 1, level, 4 * s], light, seed);
      const m = [end.x, level];
      polyline(c, [[m[0] - 7 * s, m[1] + 7 * s], [m[0] + 7 * s, m[1] - 7 * s]], theme.strong, 3);
    }
    if (open) beam(c, [start, level, 5 * s], [upTo_, level, 5 * s], light, seed);
    if (amp && f.out > 0) beam(c, [amp.x + 22 * s, level, 6 * s], [last, level, 7 * s], light, train ? seed : bright(f.out));
    if (crystal) { // focused into the crystal and out again, with the doubled light in the middle of what is left
      const it = f.green;
      const [a, b] = [crystal.x - 18 * s, crystal.x + 18 * s];
      const share = it && !it.why ? it.power / (it.power + it.left) : 0;
      const lit = train ? seed : bright(f.out);
      for (const [from_, to] of [[[a, level, 6 * s], [crystal.x, level, 2 * s]], [[crystal.x, level, 2 * s], [b, level, 6 * s]]]) beam(c, from_, to, light, lit);
      beam(c, [b, level, 6 * s], [edge, level, 9 * s], light, lit * (0.25 + 0.55 * (1 - share)));
      if (share > 0) {
        const glows = train ? seed : bright(it.power);
        beam(c, [crystal.x, level, 1.2 * s], [b, level, 3 * s], greenLight, glows);
        beam(c, [b, level, 3 * s], [edge, level, 5 * s], greenLight, glows);
      }
    }
    if (train?.kind === "lock") { // each time the pulse comes to the mirror some of it goes out
      const gap = 2 * (end.x - places.mirror.x);
      for (let d = (((state.t / PULSE_TURN + 0.5) % 1) * gap); start + d < edge; d += gap) blob(c, start + d, level, 9 * s, 7 * s, crystal && start + d > crystal.x && f.green && !f.green.why ? greenLight : light, 0.9);
    }
    if (mirrored && end && p.end === "grating") beam(c, [end.x, mid, 3 * s], [end.x, mid - 40 * s, 3 * s], light, 0.4 * bright(f.other));
    const green = crystal && f.green && !f.green.why ? f.green : null;
    const words = `${(green ? green.lambda : f.lambda).toFixed(3)} nm`;
    label(c, theme, words, edge - 2, level - 14 * s, { align: "right", font: `600 ${slim ? 12 : 14}px ${SANS}`, style: theme.strong });
    label(c, theme, say(green ? green.power : f.out), edge - 2, level + 22 * s + 4, { align: "right", font: `600 ${slim ? 12 : 14}px ${SANS}`, style: green ? greenLight : light });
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
  if (has("pulse")) part(c, p.pulse, places.pulse.x, mid + down("pulse"), s, theme, { on: !f.shut });
  if (amp) part(c, p.amp, amp.x, amp.y + down("amp"), s, theme, { on: lasing });
  if (has("double")) part(c, p.double, places.double.x, places.double.y + down("double"), s, theme, { on: lasing });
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
    const at = id === "oven" ? places.double : id === "drive" || id === "feedin" ? places.amp : g;
    if (id === "oven" ? !has("double") : id === "drive" || id === "feedin" ? !amp : !has("gain")) continue;
    polyline(c, [[bx + bw / 2, by], [at.x + (id === "temp" ? 6 : id === "current" ? -6 : 0) * s, rail - 4]], id === "temp" || id === "oven" ? cool : theme.rule, 1.2);
    const live = keep.held?.box === id || keep.near === id;
    box(c, bx, by, bw, bh, 5, theme.well, live ? theme.strong : id === "temp" || id === "oven" ? cool : theme.soft, live ? 1.8 : 1);
    const reads = { current: () => `${(p.current * f.up).toFixed(1)} mA`, temp: () => `${f.temp.toFixed(2)} °C`, pump: () => `${(p.pump * f.up).toFixed(2)} W`, drive: () => `${p.drive.toFixed(2)} A`, feedin: () => `${p.feedin.toFixed(1)} W`, oven: () => `${p.oven.toFixed(2)} °C` }[id]();
    label(c, theme, reads, bx + bw / 2, by + bh / 2 + 4, { align: "center", font: `${slim ? 11 : 12}px ${SANS}` });
  }
  if (end && !slim) label(c, theme, `${+p.length.toPrecision(3)} mm`, end.x, rail + 18, { align: "center", style: theme.soft });
}
/** A photon: a short wave that swings with its place, so that two at one place are in step. */
export function packet(x, y, long, high, way) {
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
  const [pump, light] = theme.apart;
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
    shape(c, [[X(FIELD.from), y], [X(FIELD.to), y], [X(FIELD.to), y + h], [X(FIELD.from), y + h]], pump, null);
    c.globalAlpha = 1;
    const [lifted, low] = [[], []];
    for (const [ax, ay, up, age, by] of it.atoms) {
      const [px, py] = [X(ax), Y(ay)];
      if (up) {
        if (age < 0.25) polyline(c, [[px, py + 16 * (1 - age / 0.25) + size], [px, py + size]], pump, 1.4); // the pump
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
    stamps(c, lifted, same("lifted", [size + 1, size + 1], size), (on, px, py) => disc(on, px, py, size, pump));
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
    if (f.shut) { // the gate of the Q-switch
      const gx = X(FIELD.to + 0.02);
      shape(c, [[gx, y + 3], [gx + 5, y + 3], [gx + 5, y + h - 3], [gx, y + h - 3]], theme.apart[0], null);
      if (!slim) label(c, theme, "shut", gx - 5, y + 16, { align: "right", style: theme.apart[0] });
    }
    if (before) {
      c.globalAlpha = 0.55;
      shape(c, [[X(FIELD.front), y + 3], [X(FIELD.front) + 4, y + 3], [X(FIELD.front) + 4, y + h - 3], [X(FIELD.front), y + h - 3]], theme.strong, null);
      c.globalAlpha = 1;
    }
  });
  const words = w < 800 ? "Inside the gain, slowed down" : "Inside the gain, slowed down: a photon that passes a lifted atom makes it give another like itself";
  label(c, theme, words, x + 2, y - 6, { style: theme.soft, font: `${slim ? 11 : 12}px ${SANS}` });
  label(c, theme, slim ? `lifted ${it.lifted}, needed ${FIELD.needed}` : `lifted ${it.lifted}, threshold ${FIELD.needed}`, x + w - 2, y - 6, { align: "right", style: it.lifted >= FIELD.needed ? pump : theme.soft, font: `${slim ? 11 : 12}px ${SANS}` });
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
  const slim = layout(state).rows > 1;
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
export function pane(c, theme, [x, y, w, h], title, left = 40) {
  c.font = `12px ${SANS}`;
  label(c, theme, title, x + 2, y + 12, { style: theme.soft });
  return [x + left, y + 20, w - left - 4, max(h - 20 - 34, 10)];
}
export function cut(c, [x, y, w, h], f) {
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
  const [pump, light] = theme.apart;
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
      shape(c, [[gain[0][0], Y(0)], ...gain, [gain.at(-1)[0], Y(0)]], pump, null);
      c.globalAlpha = 1;
      polyline(c, gain, pump, 2);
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
    label(c, theme, "what there is", x + 6, y + 29, { style: pump });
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
/** One pulse in time. For a Q-switch with the gain that it uses up. */
function pulsed(c, { frame: f, theme }, at) {
  const it = f.pulse;
  const [pump, light] = theme.apart;
  if (!it?.lasts) { const [x, y, w, h] = pane(c, theme, at, "A pulse"); return label(c, theme, f.works ? "no pulse fits" : "it has to lase first", x + w / 2, y + h / 2, { align: "center", style: theme.soft }); }
  const [unit, words] = [[1e-3, "ms"], [1e-6, "µs"], [1e-9, "ns"], [1e-12, "ps"], [1e-15, "fs"]].find(([u]) => 2 * it.lasts >= 1.5 * u) ?? [1e-15, "fs"];
  const top = it.peak;
  const [size, big] = [[1e6, "MW"], [1e3, "kW"], [1, "W"], [1e-3, "mW"]].find(([u]) => top >= u) ?? [1e-3, "mW"];
  const frame = pane(c, theme, at, `Power, ${big}`, 40);
  const [x, y, w, h] = frame;
  const gate = it.kind === "gate";
  const [from, to] = gate ? [-2.5 * it.lasts, 5 * it.lasts] : [-3 * it.lasts, 3 * it.lasts];
  const high = upTo((top / size) * 1.08);
  const X = (t) => x + ((t - from) / (to - from)) * w;
  const Y = (v) => y + h - (v / size / high) * h;
  axes(c, theme, frame, { bottom: { at: (v) => X(v * unit), ticks: even(from / unit, to / unit, 5), name: `Time, ${words}` }, left: { at: (v) => Y(v * size), ticks: even(0, high, 4) } });
  cut(c, frame, () => {
    if (gate) {
      polyline(c, [[x, y + h - (1 / it.before) * h * 0.92], [x + w, y + h - (1 / it.before) * h * 0.92]], theme.rule, 1, [3, 3]);
      polyline(c, [[x, y + h * 0.08], ...it.shape.map(([t, , g]) => [X(t), y + h - (g / it.before) * h * 0.92]), [x + w, y + h - (it.after / it.before) * h * 0.92]], pump, 1.8);
      polyline(c, it.shape.map(([t, v]) => [X(t), Y(v)]), light, 2.2);
    } else {
      const points = Array.from({ length: 121 }, (_, i) => { const t = from + ((to - from) * i) / 120; return [t, top / cosh(t / it.T) ** 2]; });
      c.globalAlpha = 0.2;
      shape(c, points.map(([t, v]) => [X(t), Y(v)]), light, null);
      c.globalAlpha = 1;
      polyline(c, points.map(([t, v]) => [X(t), Y(v)]), light, 2.2, it.works ? [] : [4, 4]);
    }
  });
  c.font = `12px ${SANS}`;
  if (gate) { label(c, theme, "gain left", x + w - 6, y + h - (it.after / it.before) * h * 0.92 - 6, { align: "right", style: pump }); label(c, theme, "light", X(it.lasts * 0.7) + 4, y + 16, { style: light }); }
  else {
    const say = it.lasts >= 1e-12 ? `${+(it.lasts * 1e12).toPrecision(3)} ps` : `${+(it.lasts * 1e15).toPrecision(3)} fs`;
    polyline(c, [[X(-it.lasts / 2), Y(top / 2)], [X(it.lasts / 2), Y(top / 2)]], theme.strong, 1.6);
    label(c, theme, say, X(it.lasts / 2) + 8, Y(top / 2) + 4, { style: theme.strong });
    if (!it.works) label(c, theme, "would not last", x + 6, y + 16, { style: theme.soft });
  }
}
/** The comb: its lines from zero frequency on, drawn far too few, and what a photodiode sees of them. */
function teeth(c, { frame: f, theme, params: p }, at) {
  const it = f.pulse;
  const [cool, light] = theme.apart;
  const [ox, oy, ow, oh] = at;
  if (!it?.works) { const [x, y, w, h] = pane(c, theme, at, "The comb"); return label(c, theme, "it takes a pulse that lasts", x + w / 2, y + h / 2, { align: "center", style: theme.soft }); }
  const wide = Boolean(f.amp?.wide);
  const upper = max(oh * 0.52, 70);
  c.font = `12px ${SANS}`;
  label(c, theme, ow < 280 ? "Frequency, from zero" : "Frequency from zero, with far too few teeth", ox + 2, oy + 12, { style: theme.soft });
  const [x, y, w, h] = [ox + 8, oy + 22, ow - 16, upper - 40];
  const count = 22;
  const gap = w / (count + 0.6);
  const off = it.comb.slips * gap;
  polyline(c, [[x, y + h], [x + w, y + h]], theme.rule, 1.4);
  for (let n = 0; n <= count; n++) {
    const px = x + off + n * gap;
    if (px > x + w) break;
    const u = (n - 11.5) / 2.2;
    const tall = wide ? (n >= 6 && n <= 18 ? 0.55 + 0.35 * exp(-u * u) : 0) : exp(-u * u);
    polyline(c, [[px, y + h], [px, y + h - 4]], theme.soft, 1);
    if (tall > 0.02) polyline(c, [[px, y + h], [px, y + h - tall * h]], light, 2);
  }
  polyline(c, [[x, y + h - 9], [x, y + h + 6]], theme.strong, 1.6);
  if (off > 1) { polyline(c, [[x, y + h - 14], [x + off, y + h - 14]], cool, 3); }
  label(c, theme, "0", x - 3, y + h + 16, { style: theme.soft });
  label(c, theme, "offset", x + 12, y + h + 16, { style: cool });
  if (wide) { // the line at n, doubled, next to the line at 2n
    const [a, b] = [x + off + 7 * gap, x + off + 14 * gap];
    polyline(c, [[a, y + 6], [a, y], [b + off, y], [b + off, y + 8]], cool, 1.5);
    label(c, theme, "doubled", a - 5, y + 5, { align: "right", style: cool, font: `11px ${SANS}` });
  }
  const frame = pane(c, theme, [ox, oy + upper, ow, oh - upper], ow < 280 ? "Beats that are heard" : wide ? "What the detector hears, from f and 2f" : "What a photodiode hears", 14);
  const [fx, fy, fw, fh] = frame;
  const end = 1.15 * it.rate;
  const [unit, words] = it.rate >= 1e9 ? [1e9, "GHz"] : [1e6, "MHz"];
  const X = (v) => fx + (v / end) * fw;
  axes(c, theme, frame, { bottom: { at: (v) => X(v * unit), ticks: even(0, end / unit, 5), name: `Frequency, ${words}` } });
  cut(c, frame, () => {
    polyline(c, [[X(it.rate), fy + fh], [X(it.rate), fy + 4]], light, 2.4);
    if (wide) for (const v of [it.comb.offset, it.rate - it.comb.offset]) polyline(c, [[X(v), fy + fh], [X(v), fy + fh * 0.42]], cool, 2.4);
  });
  if (wide && fh > 26) label(c, theme, "offset", X(it.comb.offset) + (it.comb.slips > 0.8 ? -6 : 5), fy + fh * 0.42 + 10, { style: cool, align: it.comb.slips > 0.8 ? "right" : "left", font: `11px ${SANS}` });
}
/** The doubled light against the temperature of its crystal. */
function doubling(c, { frame: f, params: p, theme }, at) {
  const it = f.green;
  const [, , greenLight] = theme.apart;
  if (!it || it.why) { const [x, y, w, h] = pane(c, theme, at, "Doubled light"); return label(c, theme, { short: "its numbers end before", wide: "too wide a spectrum" }[it?.why] ?? "it has to lase first", x + w / 2, y + h / 2, { align: "center", style: theme.soft }); }
  const most = max(...it.curve.map((r) => r[1]), it.power, 1e-12);
  const [unit, words] = [[1, "W"], [1e-3, "mW"], [1e-6, "µW"], [1e-9, "nW"]].find(([u]) => most >= u) ?? [1e-9, "nW"];
  const frame = pane(c, theme, at, `Doubled light, ${words}`, 40);
  const [x, y, w, h] = frame;
  const [from, to] = [min(it.curve[0][0], p.oven), max(it.curve.at(-1)[0], p.oven)];
  const top = upTo((most * 1.05) / unit);
  const X = (v) => x + ((v - from) / (to - from)) * w;
  const Y = (v) => y + h - (v / unit / top) * h;
  axes(c, theme, frame, { bottom: { at: X, ticks: even(from, to, 4), name: w < 200 ? "Its temperature, °C" : "Temperature of the crystal, °C" }, left: { at: (v) => Y(v * unit), ticks: even(0, top, 4) } });
  cut(c, frame, () => {
    c.globalAlpha = 0.18;
    shape(c, [[X(it.curve[0][0]), Y(0)], ...it.curve.map(([t, v]) => [X(t), Y(v)]), [X(it.curve.at(-1)[0]), Y(0)]], greenLight, null);
    c.globalAlpha = 1;
    polyline(c, it.curve.map(([t, v]) => [X(t), Y(v)]), greenLight, 2.2);
    polyline(c, [[X(p.oven), y], [X(p.oven), y + h]], theme.rule, 1, [3, 3]);
  });
  disc(c, X(p.oven), Y(it.power), 4.5, theme.strong);
}
const GRAPHS = { double: doubling, power, start: starting, pulse: pulsed, comb: teeth };
export function chart(c, state) {
  const { frame: f, w, h } = state;
  c.font = `12px ${SANS}`;
  const at = [0, 0, w, h];
  return (GRAPHS[f.graph] ?? strip)(c, state, at);
}

// --- a hand ----------------------------------------------------------------------------------------------------------------------
const NUMBERS = { current: [0.25, 1], temp: [0.05, 2], pump: [0.05, 2], drive: [0.01, 2], feedin: [0.1, 1], oven: [0.05, 2] };
const nameOf = (id) => ({ lens: "lens", filter: "filter", back: "mirror", taper: "amp", fibre: "amp", octave: "amp", ktp: "double", mgln: "double", gate: "pulse", locker: "pulse" })[id] ?? (["coupler", "eye", "grating"].includes(id) ? "end" : "gain");
const partOn = (name, p) => ({ gain: p.gain, lens: "lens", filter: "filter", mirror: "back", end: p.end, amp: p.amp, pulse: p.pulse, double: p.double })[name];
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
