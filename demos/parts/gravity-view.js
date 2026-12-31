// The pictures of demos/gravity-entanglement.js: both masses' fringes as one map, with the masses, A's state and the entanglement beside it, and a second map of
// the masses and distances for which it could work. What a hand does on them is here too.

import { axes, legend } from "../kit/axes.js";
import { css, phaseColour } from "../kit/colour.js";
import { NIGHT, SANS, disc, pixels, polyline } from "../kit/draw.js";
import { gentle, touching } from "../kit/gentle.js";
import { WAYS, amplitude, both, most, radius, verdict } from "./gravity.js";

const { PI, abs, cos, floor, hypot, log10, max, min, sin, sqrt } = Math;
const REACH = 3 * PI; // of the phases on the map, either way from 0
export const PICO = 1e-15; // a picogram in kg
export const MICRO = 1e-6; // a micrometre in m
const UP = ["⁰", "¹", "²", "³", "⁴", "⁵", "⁶", "⁷", "⁸", "⁹"];
const power = (e) => `10${e < 0 ? "⁻" : ""}${[...String(abs(e))].map((d) => UP[d]).join("")}`;
/** "3 × 10⁻¹⁴", with as many digits as asked for at most. */
export function times(v, digits = 2) {
  const e = floor(log10(v) + 1e-9);
  const lead = Number((v / 10 ** e).toPrecision(digits));
  return lead === 1 ? power(e) : lead >= 10 ? power(e + 1) : `${lead} × ${power(e)}`;
}
export const micro = (v) => `${v < 9.95 ? +v.toFixed(1) : Math.round(v)} µm`;
export const seconds = (v) => (v >= 0.0995 ? `${v < 9.95 ? v.toFixed(1) : Math.round(v)} s` : `${+(1000 * v).toPrecision(2)} ms`);
export const sizeOf = (p) => radius(p.mass * PICO, 1000 * p.density);

// --- where things are ---------------------------------------------------------------------------------------------------------------------
/** The map at the left with a strip for each mass's own fringes, and beside it the masses, the arrows and the curve. On a phone all of that goes under the map, and where it is
 *  short too, the arrows and the curve stay beside it. */
export function layoutOf({ w, h, room = 0, head = 0 }) {
  const small = w < 620;
  const [top, bottom] = [head + (head ? 36 : 26), h - room - 8];
  const short = small && bottom - top < 520;
  const strip = short ? 28 : small ? 34 : 46; // for the fringes of one mass
  const lead = strip + 20;
  if (w < 300 && short) { // a stamp: the map by itself
    const size = max(min(w - lead - 8, bottom - top - strip - 12), 0);
    return { small, map: { x: (w - size + strip + 12) / 2, y: top, size, strip }, lab: { x: 0, y: 0, w: 0, h: 0 }, arrows: [0, 0, 0], curve: [0, 0, 0, 0] };
  }
  if (short) {
    const foot = bottom - top < 280 ? 0 : 0.33 * (bottom - top); // on a phone held sideways there is no room for the masses
    const side = max(min(bottom - top - foot - strip - (foot ? 52 : 20), w - lead - 150), 0);
    const map = { x: 10 + lead, y: top, size: side, strip };
    const x = map.x + side + 54;
    const wide = max(w - 14 - x, 0);
    const r = min(wide / 2, 0.19 * (side + strip));
    const under = top + 2 * r + 50;
    return { small, map, lab: { x: 14, y: bottom - foot, w: w - 28, h: foot }, arrows: [x - 8 + wide / 2, top + r + 15, r], curve: [x, under, wide, max(top + side + strip - under, 0)] };
  }
  if (small) {
    const side = min(w - lead - 14, 0.47 * (bottom - top));
    const map = { x: (w - side - lead) / 2 + lead, y: top, size: side, strip };
    const from = top + side + strip + 54;
    const foot = bottom - from;
    const lab = { x: 14, y: from, w: w - 28, h: 0.45 * foot };
    const under = from + lab.h + 36;
    const half = (w - 28 - 44) / 2;
    return { small, map, lab, arrows: [14 + half / 2, (under + bottom) / 2, min(half, bottom - under) / 2 - 16], curve: [14 + half + 44, under, half, bottom - under - 22] };
  }
  const side = min(bottom - top - strip - 40, 0.61 * w - lead - 24);
  const map = { x: 24 + lead, y: top, size: side, strip };
  const x = map.x + side + 40;
  const wide = w - 20 - x;
  const lab = { x, y: top + 6, w: wide, h: 0.46 * (bottom - top) };
  const under = lab.y + lab.h + 44;
  const half = (wide - 46) / 2;
  const tall = min(bottom - under - 26, half * 1.15);
  return { small: wide < 420, map, lab, arrows: [x + half / 2, under + tall / 2, min(half, tall) / 2 - 16], curve: [x + half + 46, under, half, tall] };
}
/** The second picture: masses along it and distances up it. */
const RANGE = { mass: [0.1, 1e4], gap: [5, 1000] };
export const frameOf = ({ w, h, room = 0, head = 0 }) => [w < 620 ? 66 : 84, head + (head ? 36 : 26), max(w - (w < 620 ? 80 : 114), 0), max(h - room - 48 - head - (head ? 36 : 26), 0)];
const LEAST = 20; // Points across or up. What gets less than that in a very small picture is left out.
const roomFor = (lab) => min(lab.w, lab.h) > 2 * LEAST;
const scales = ([x, y, w, h]) => {
  const go = ([a, b], v) => log10(v / a) / log10(b / a);
  const back = ([a, b], s) => a * (b / a) ** min(max(s, 0), 1);
  return { px: (m) => x + w * go(RANGE.mass, m), py: (d) => y + h * (1 - go(RANGE.gap, d)), mass: (px) => back(RANGE.mass, (px - x) / w), gap: (py) => back(RANGE.gap, 1 - (py - y) / h) };
};
export const settingsAt = (p, mass, gap) => ({
  layout: p.layout, split: p.split * MICRO, gap: gap * MICRO, mass: mass * PICO, density: 1000 * p.density, eps: p.eps, near: p.casimir === "on", pressure: 10 ** p.pressure, temperature: p.temperature, loss: p.loss,
});

/** The next width of the view, in µm, that everything fits into. It goes in steps, so that a change of a distance can be seen. */
const roomy = (v) => {
  const p = 10 ** floor(log10(v));
  return [1, 1.4, 2, 2.8, 4, 5.6, 8, 10].map((m) => m * p).find((x) => x >= v * 1.001);
};
/** Where the four places are on the picture: A's left and right, then B's. */
function places(lab, { layout, split, gap, mass }, view) {
  const line = layout === "line";
  const wide = roomy(line ? 2 * split + gap : split * 1.25);
  const tall = roomy(line ? 1 : gap * 1.2);
  const size = min(max(17 * (mass / 10) ** (1 / 6), 9), 0.042 * lab.w, 28);
  const across = lab.w - 2 * size - 8;
  // In line everything is to scale along the line. Side by side both directions share one scale.
  const scale = view ?? (line ? across / wide : min(across / wide, (lab.h - 2 * size - (lab.h < 150 ? 18 : 40)) / tall));
  const [cx, cy] = [lab.x + lab.w / 2, lab.y + lab.h * (line ? 0.5 : 0.48)];
  const at = line
    ? [-split - gap / 2, -gap / 2, gap / 2, gap / 2 + split].map((v) => [cx + v * scale, cy])
    : [[-split, -gap], [split, -gap], [-split, gap], [split, gap]].map(([x, y]) => [cx + (x * scale) / 2, cy + (y * scale) / 2]);
  return { at, scale, size: max(min(size, 0.36 * split * scale, 0.36 * gap * scale), 4), line, cx, cy };
}


// --- a hand: pull a mass, and the distances follow, or pull the point on the second picture --------------------------------------------------
const found = (p, state) => {
  const { lab } = layoutOf(state);
  if (!roomFor(lab)) return null;
  const spot = places(lab, state.params);
  const reach = max(spot.size + 8, p.touch ? 24 : 0);
  const near = spot.at.map(([x, y], k) => [hypot(p.x - x, p.y - y), k]).sort((a, b) => a[0] - b[0])[0];
  return near[0] < reach ? { k: near[1], spot } : null;
};
const fit = (v, low = 5, high = 1000) => min(max(v, low), high);
function point(p, state, view) {
  const at = scales(frameOf(state));
  view.set({ mass: Number(at.mass(p.x).toPrecision(3)), gap: Math.round(at.gap(p.y)) });
}
const onMap = (p, state) => {
  const [x, y, w, h] = frameOf(state);
  return state.params.show === "where" && p.x >= x && p.y >= y && p.x <= x + w && p.y <= y + h;
};
const crossOf = (state) => {
  const at = scales(frameOf(state));
  return { x: at.px(state.params.mass), y: at.py(state.params.gap) };
};
export const hand = gentle({
  cursor: "default",
  down(p, state, view) {
    if (state.params.show === "where") {
      if (!onMap(p, state)) return false;
      state.keep.held = { point: true };
      return point(p, state, view);
    }
    const it = found(p, state);
    if (!it) return false;
    const { split, gap } = state.params;
    state.keep.held = { ...it, x: p.x, y: p.y, split, gap, scale: it.spot.scale };
  },
  move(p, state, view) {
    const it = state.keep.held;
    if (!it) return false;
    if (it.point) return point(p, state, view);
    const [dx, dy] = [(p.x - it.x) / it.scale, (p.y - it.y) / it.scale];
    const { k, spot: { line } } = it;
    const whole = (v) => Math.round(fit(v));
    // In line the outer places change how far each mass is split, and the inner ones how near the two come.
    if (!line) view.set({ split: whole(it.split + 2 * (k % 2 ? dx : -dx)), gap: whole(it.gap + 2 * (k > 1 ? dy : -dy)) });
    else if (k === 0 || k === 3) view.set({ split: whole(it.split + (k === 3 ? dx : -dx)) });
    else view.set({ gap: whole(it.gap + 2 * (k === 2 ? dx : -dx)) });
  },
  up: (p, state) => (state.keep.held = null),
  cancel: (p, state) => (state.keep.held = null),
  over: (p, state) => (state.keep.over = state.params.show === "map" ? found(p, state)?.k ?? null : null),
  leave: (p, state) => (state.keep.over = null),
  /** The arrow keys do what a pull does: up and right for more, by a twentieth. */
  key(key, { params }, view) {
    const step = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, 1], ArrowDown: [0, -1] }[key];
    if (!step) return false;
    const [across, up] = step;
    const micro = (v, by) => Math.round(fit(v + by * max(1, v / 20)));
    if (up) view.set({ gap: micro(params.gap, up) });
    else if (params.show === "where") view.set({ mass: Number((params.mass * 1.05 ** across).toPrecision(3)) });
    else view.set({ split: micro(params.split, across) });
    return true;
  },
}, { takes: onMap, near: (p, state) => touching(p, crossOf(state)) });

// --- drawing ------------------------------------------------------------------------------------------------------------------------------
export function draw(c, state) {
  const { frame, params, theme, keep, hands, still } = state;
  if (params.show === "where") return where(c, theme, frameOf(state), params, keep, still);
  const on = layoutOf(state);
  map(c, theme, on, frame, keep, still);
  masses(c, theme, on, frame, params, hands ? keep : {});
  arrows(c, theme, on, frame);
  curve(c, theme, on.curve, frame, params);
}

const say = (c, text, x, y, style, { size = 13, align = "left", weight = "" } = {}) => {
  c.font = `${weight} ${size}px ${SANS}`.trim();
  c.textAlign = align;
  c.fillStyle = style;
  c.fillText(text, x, y);
};
const bend = (a, b, lift) => Array.from({ length: 33 }, (_, i) => {
  const s = i / 32;
  return [a[0] + (b[0] - a[0]) * s, a[1] + (b[1] - a[1]) * s - 4 * lift * s * (1 - s)];
});

const encode = (v) => 255 * (v <= 0.0031308 ? 12.92 * v : 1.055 * min(v, 1) ** (1 / 2.4) - 0.055);

/** How often both masses leave by their upper exits, against the phase set at A and the one set at B. Along the edges is what each does by itself. */
function map(c, theme, { map: { x, y, size, strip } }, f, keep, still) {
  if (size < LEAST) return;
  const cells = still ? 200 : 120;
  const { light, ground } = theme;
  const sure = f.keep * f.keep; // what is left of the phase between the ways
  keep.map ??= {};
  pixels(c, {
    width: cells, height: cells, at: [x, y, size, size], keep: keep.map, key: [f.phase.toFixed(3), f.keep.toFixed(4), theme.name, cells].join(),
    fill: (out) => {
      for (let j = 0, q = 0; j < cells; j++) {
        const b = REACH * (1 - (2 * j + 1) / cells);
        for (let i = 0; i < cells; i++, q += 4) {
          const a = REACH * ((2 * i + 1) / cells - 1);
          const rgb = phaseColour(...amplitude(f.phase, a, b));
          const glow = both(f.phase, f.keep, a, b);
          for (let k = 0; k < 3; k++) {
            const hue = 0.35 + (rgb[k] - 0.35) * sure;
            out[q + k] = encode(ground[k] - glow * (ground[k] - hue * (light ? 0.8 : 1)));
          }
          out[q + 3] = 255;
        }
      }
    },
  });
  const [px, py] = [(a) => x + ((a + REACH) / (2 * REACH)) * size, (b) => y + ((REACH - b) / (2 * REACH)) * size];
  for (const [a, b] of f.landed) disc(c, px(a), py(b), 1.3, theme.strong);
  c.strokeStyle = theme.rule;
  c.lineWidth = 1;
  c.strokeRect(x, y, size, size);
  for (const turn of [-1, 0, 1]) {
    polyline(c, [[px(2 * PI * turn), y + size], [px(2 * PI * turn), y + size + 4]], theme.rule, 1);
    polyline(c, [[x - 4, py(2 * PI * turn)], [x, py(2 * PI * turn)]], theme.rule, 1);
  }
  // Either mass alone, whatever the other does: ½ (1 + contrast · cos), between 0 and 1 across the strip.
  const own = f.keep * cos(f.phase / 2);
  const steps = Array.from({ length: 121 }, (_, i) => REACH * (i / 60 - 1));
  const wave = (a) => (strip - 8) * (0.5 + 0.5 * own * cos(a));
  polyline(c, steps.map((a) => [px(a), y + size + strip - wave(a)]), theme.strong, 2);
  polyline(c, steps.map((b) => [x - 6 - wave(b), py(b)]), theme.strong, 2);
  say(c, "Both take their upper exit", x, y - 9, theme.soft);
  say(c, size < 200 ? "A alone" : "A alone, against the phase set at A", x + size / 2, y + size + strip + 15, theme.soft, { size: 12, align: "center" });
  c.save();
  c.translate(x - strip - 6, y + size / 2);
  c.rotate(-PI / 2);
  say(c, size < 200 ? "B alone" : "B alone, against the phase set at B", 0, 0, theme.soft, { size: 12, align: "center" });
  c.restore();
}

/** A's state on the equator of its ball, seen from above: if B was left, if B was right, and by itself, which is the middle of the two. */
function arrows(c, theme, { arrows: [x, y, r], small }, f) {
  if (r < 12) return;
  disc(c, x, y, r, null, theme.rule, 1.25);
  const arrow = (angle, long, colour, wide, dash = []) => {
    const end = [x - r * long * sin(angle), y - r * long * cos(angle)];
    polyline(c, [[x, y], end], colour, wide, dash);
    disc(c, ...end, wide + 2.5, colour);
    return end;
  };
  const hue = (angle) => css(phaseColour(cos(angle), sin(angle)), theme.light ? 0.8 : 1);
  const half = f.phase / 2;
  const ends = [arrow(-half, f.keep, hue(-half), 2.5), arrow(half, f.keep, hue(half), 2.5, [5, 4])];
  polyline(c, ends, theme.rule, 1);
  arrow(0, f.keep * cos(half), theme.strong, 4);
  if (r > 32 && abs(sin(half)) > 0.3 && f.keep > 0.3) { // room for the words
    for (const [k, words] of [[0, "B left"], [1, "B right"]]) {
      const [u, v] = ends[k];
      const down = cos(half) < 0; // past the sides the words go under the tips
      say(c, words, x + (u - x) * 0.92, v + (down ? 21 : -11), theme.soft, { size: 12, align: "center" });
    }
  }
  say(c, "A's state", x, y - r - 24, theme.soft, { align: "center" });
}

function masses(c, theme, { lab, small }, f, p, keep) {
  if (!roomFor(lab)) return;
  const spot = places(lab, p, keep.held?.scale);
  const { at, size, line } = spot;
  c.textBaseline = "alphabetic";
  say(c, { quantum: lab.w < 300 ? "Four ways at once" : "Four ways at once, each with a phase of its own", measured: "Four ways, watched by gravity", mean: "Each feels the other's average place", none: "Four ways, and no gravity" }[p.gravity], lab.x, lab.y - 14, theme.soft);

  // Each way is a line between a place of A and one of B, as strong as the pull there, with a dial that shows its phase.
  const dial = min(small ? 10 : 15, line ? 15 : 0.2 * hypot(at[2][0] - at[0][0], at[2][1] - at[0][1]));
  const pulled = f.apart.map((r) => min(...f.apart) / r);
  const high = lab.h / 2 - dial - 8;
  WAYS.forEach(([a, b], k) => {
    const [from, to] = [at[a], at[2 + b]];
    const inner = line && k === 2;
    const cramped = inner && to[0] - from[0] < 2 * (size + dial + 5);
    const lift = !line ? 0 : [0.62 * high, high, 0, -0.8 * high][k];
    const path = bend(from, to, lift);
    const active = p.gravity !== "none" || p.casimir === "on";
    polyline(c, path, theme.veil(active ? 0.22 + 0.4 * pulled[k] ** 2 : 0.14), 1 + 4.5 * pulled[k] ** 2, p.gravity === "quantum" ? [] : [5, 5]);
    // Diagonals cross, so their dials sit a third of the way along.
    let [x, y] = line ? path[16] : path[[16, 10, 10, 16][k]];
    if (cramped) y -= size + dial + 6;
    const angle = f.phases[k];
    disc(c, x, y, dial, css(phaseColour(cos(angle), sin(angle)), theme.light ? 0.85 : 1), theme.paper, 3);
    polyline(c, [[x, y], [x + (dial - 3) * sin(angle), y - (dial - 3) * cos(angle)]], NIGHT.black, 2.5);
    if (!small || !line) {
      const words = micro(f.apart[k] / MICRO);
      if (line ? !cramped : k === 0 || k === 3) say(c, words, line ? x : x + (k ? dial + 7 : -dial - 7), line ? y + (k === 3 ? dial + 15 : -dial - 6) : y + 4, theme.soft, { size: 12, align: line ? "center" : k ? "left" : "right" });
    }
  });

  // The masses. Each is in both of its places, so both are half there.
  ["A", "B"].forEach((name, m) => {
    const [l, r] = [at[2 * m], at[2 * m + 1]];
    polyline(c, [l, r], theme.rule, 1.5, [2, 5]);
    for (const [s, q] of [[0, l], [1, r]]) {
      const lit = keep.over === 2 * m + s || keep.held?.k === 2 * m + s;
      disc(c, ...q, size, theme.paper);
      disc(c, ...q, size, m ? theme.veil(0.08) : theme.veil(0.5), lit ? theme.strong : theme.ink, lit ? 3 : 1.75);
      if (size > 8) {
        c.textBaseline = "middle";
        say(c, name, q[0], q[1] + 0.5, theme.strong, { align: "center", weight: "600", size: min(15, size) });
        c.textBaseline = "alphabetic";
      }
    }
  });

  // What the distances are, along the bottom.
  const y = lab.y + lab.h - 2;
  const spans = line ? [[at[0][0], at[1][0], p.split], [at[1][0], at[2][0], p.gap], [at[2][0], at[3][0], p.split]] : [[at[2][0], at[3][0], p.split]];
  for (const [x0, x1, v] of spans) {
    polyline(c, [[x0, y - 4], [x0, y + 4]], theme.rule, 1);
    polyline(c, [[x1, y - 4], [x1, y + 4]], theme.rule, 1);
    polyline(c, [[x0, y], [x1, y]], theme.rule, 1);
    c.font = `12px ${SANS}`;
    const words = micro(v);
    const wide = c.measureText(words).width;
    if (wide + 14 < x1 - x0) {
      c.fillStyle = theme.paper;
      c.fillRect((x0 + x1) / 2 - wide / 2 - 5, y - 8, wide + 10, 16);
      say(c, words, (x0 + x1) / 2, y + 4, theme.soft, { size: 12, align: "center" });
    }
  }
}

function curve(c, theme, box, f, p) {
  const [x, y, w, h] = box;
  if (min(w, h) < LEAST) return;
  const px = (s) => x + s * w;
  const py = (v) => y + h - v * h;
  c.font = `12px ${SANS}`;
  axes(c, theme, box, {
    bottom: { at: (s) => px(s), ticks: [[0, "0"], [0.5, seconds(f.held / 2)], [1, seconds(f.held)]] },
    left: { at: py, ticks: [[0, "0"], [0.5, "½"], [1, "1"]] },
  });
  say(c, "Entanglement", x - 34, y - 13, theme.soft);
  const at = (list, to = 1) => {
    const out = [];
    const n = list.length - 1;
    for (let i = 0; i <= n * to; i++) out.push([px(i / n), py(list[i])]);
    return out;
  };
  if (p.gravity === "quantum") polyline(c, at(f.clean), theme.rule, 1.25, [3, 4]);
  polyline(c, at(f.curve), theme.bar, 1.5);
  const done = [...at(f.curve, f.at), [px(f.at), py(f.entangled)]];
  c.beginPath();
  done.forEach(([a, b], i) => c[i ? "lineTo" : "moveTo"](a, b));
  c.lineTo(px(f.at), py(0));
  c.lineTo(px(0), py(0));
  c.fillStyle = theme.veil(0.12);
  c.fill();
  polyline(c, done, theme.strong, 2.5);
  disc(c, px(f.at), py(f.entangled), 5, theme.strong);
  if (p.gravity === "quantum" && w > 270) legend(c, theme, [["gravity alone, no gas", theme.rule, 1.25, [3, 4]]], [x + w - 144, y - 13, 160]);
}

// --- where it could work --------------------------------------------------------------------------------------------------------------------
const WHY = { gas: "The loss is faster", casimir: "The Casimir force is too strong", touch: "They would touch", null: "Gravity could show here" };
function where(c, theme, box, p, keep, still) {
  const [x, y, w, h] = box;
  if (min(w, h) < LEAST) return;
  const { px, py, mass, gap } = scales(box);
  const [cols, rows] = [Math.round(w / 2), Math.round(h / 2)];
  keep.where ??= {};
  const sums = {}; // the middle of each part, for its name
  const key = [p.layout, p.split, p.density, p.eps, p.casimir, p.pressure, p.temperature, p.loss, theme.name, cols, rows].join();
  if (keep.whereKey !== key || still) {
    for (let j = 0; j < 40; j++) for (let i = 0; i < 40; i++) {
      const { why } = verdict(settingsAt(p, mass(x + ((i + 0.5) * w) / 40), gap(y + ((j + 0.5) * h) / 40)));
      const s = (sums[why] ??= { n: 0, x: 0, y: 0 });
      s.n++;
      s.x += (i + 0.5) / 40;
      s.y += (j + 0.5) / 40;
    }
    keep.whereKey = key;
    keep.whereSums = sums;
  }
  // Greys only: plain and light where it could work, stippled for gas, hatched for the Casimir force, dark where the masses would touch.
  pixels(c, {
    width: cols, height: rows, at: [x, y, w, h], smooth: false, keep: keep.where, key,
    fill: (out) => {
      for (let j = 0, q = 0; j < rows; j++) for (let i = 0; i < cols; i++, q += 4) {
        const { why } = verdict(settingsAt(p, mass(x + ((i + 0.5) * w) / cols), gap(y + ((j + 0.5) * h) / rows)));
        const shade = why === null ? 0.24 : why === "gas" ? (i % 7 === 0 && j % 7 === 0 ? 0.42 : 0.03) : why === "casimir" ? ((i + j) % 8 === 0 ? 0.3 : 0.06) : 0;
        for (let k = 0; k < 3; k++) out[q + k] = theme.tone(k, shade);
        out[q + 3] = 255;
      }
    },
  });
  // The lossless time, in which gravity alone would entangle them fully: Φ grows as the mass squared, so each line is known in closed form.
  c.save();
  c.beginPath();
  c.rect(x, y, w, h);
  c.clip();
  for (const t of [0.01, 1, 100, 1e4]) {
    const line = Array.from({ length: 61 }, (_, i) => {
      const d = RANGE.gap[0] * (RANGE.gap[1] / RANGE.gap[0]) ** (i / 60);
      return [px(10 * sqrt(verdict(settingsAt(p, 10, d)).time / t)), py(d)];
    });
    polyline(c, line, theme.veil(0.5), 1, [2, 4]);
    const at = line.findLast(([a, b]) => a > x + 24 && a < x + w - 44 && b < y + h - 14 && b > y + 18);
    if (at) say(c, t >= 1e4 ? "3 hours" : seconds(t), at[0] + 5, at[1] + 10, theme.soft, { size: 12 });
  }
  c.restore();
  c.font = `12px ${SANS}`;
  axes(c, theme, box, {
    bottom: { at: px, ticks: [0.1, 1, 10, 100, 1000, 1e4].map((m) => [m, `${times(m * PICO)}${w < 480 ? "" : " kg"}`]), name: "Each mass" + (w < 480 ? ", kg" : "") },
    left: { at: py, ticks: [5, 10, 20, 50, 100, 200, 500, 1000].map((d) => [d, micro(d)]) },
  });
  say(c, w < 480 ? "How near they come, if gravity is quantum" : `How near they come, if gravity is quantum and each mass is split by ${micro(p.split)}`, x - 60, y - 10, theme.soft);
  // What is set now, and the words beside it.
  const now = verdict(settingsAt(p, p.mass, p.gap));
  const [mx, my] = [px(p.mass), py(p.gap)];
  const top = most(now.rate, now.lost);
  const when = top.time < 1e4 ? seconds(top.time) : `${times(top.time)} s`;
  const words = now.why === null ? (top.value > 0.97 ? `fully entangled in ${when}` : top.value < 0.01 ? "hardly entangled" : `at most ${top.value.toFixed(2)}, after ${when}`) : now.why === "casimir" ? "not by gravity alone" : now.why === "gas" ? "never by gravity alone" : "touching";
  c.font = `13px ${SANS}`;
  const told = c.measureText(words).width;
  const right = mx + told + 20 > x + w;
  const left = right ? mx - 18 - told : mx + 10;
  // What each part is called.
  for (const [why, s] of Object.entries(keep.whereSums)) {
    if (s.n < 60) continue;
    const words = WHY[why];
    c.font = `600 13px ${SANS}`;
    const wide = c.measureText(words).width;
    const cx = fit(x + (s.x / s.n) * w, x + wide / 2 + 8, x + w - wide / 2 - 8);
    let cy = y + (s.y / s.n) * h;
    if (abs(cy - 3 - (my - 14)) < 21 && cx - wide / 2 - 6 < left + told + 8 && cx + wide / 2 + 6 > left) cy = my - 36; // off the words at the point
    if (cy < y + 14) continue;
    c.fillStyle = theme.sheer(0.75);
    c.fillRect(cx - wide / 2 - 6, cy - 13, wide + 12, 19);
    say(c, words, cx, cy + 1, theme.strong, { align: "center", weight: "600" });
  }
  // The proposal has a ring of its own.
  const [ax, ay] = [px(10), py(200)];
  disc(c, ax, ay, 5, theme.paper, theme.strong, 1.75);
  say(c, "2017", ax - 9, ay + 4, theme.ink, { size: 12, align: "right" });
  disc(c, mx, my, 8, theme.strong, theme.paper, 2);
  c.fillStyle = theme.sheer(0.75);
  c.fillRect(left, my - 23, told + 8, 18);
  say(c, words, right ? mx - 14 : mx + 14, my - 9, theme.strong, { align: right ? "right" : "left" });
}
