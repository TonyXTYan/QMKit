// The pictures of the photon pair lab: the crystal with its beams, how well it matches, and four large pictures of what comes out.

import { axes, even } from "../kit/axes.js";
import { phaseColour } from "../kit/colour.js";
import { NIGHT, SANS, disc, percent, pixels, polyline, signed } from "../kit/draw.js";
import { gentle } from "../kit/gentle.js";
import { light } from "../kit/light.js";
import { ANGLES, DEGREE, NONE, SOURCES, bandOf, bothPass, limitsOf, poled, pulsed, typeOf } from "./spdc.js";

const { PI, abs, cos, exp, floor, max, min, round, sin, sqrt } = Math;

/** A colour for each place in the band that is shown, from −1 for the reddest photon to 1 for the bluest. Not the true one: most of this light is infrared. */
export const hue = (u) => light(u < 0 ? 545 - 105 * u : 545 - 110 * u);
const byte = (v) => {
  const c = min(max(v, 0), 1);
  return 255 * (c <= 0.0031308 ? 12.92 * c : 1.055 * c ** (1 / 2.4) - 0.055);
};
const ink = (rgb, a = 1) => `rgb(${rgb.map((v) => round(byte(v))).join(" ")} / ${a})`;
const bytes = (hex) => [1, 3, 5].map((i) => (parseInt(hex.slice(i, i + 2), 16) / 255) ** 2.2);
export const nm = (v) => (v >= 1000 ? `${(v / 1000).toFixed(3)} µm` : `${v.toFixed(1)} nm`);
const time = (fs) => (abs(fs) >= 995 ? `${signed(fs / 1000, abs(fs) < 9950 ? 2 : 1)} ps` : `${signed(fs, 0)} fs`);
export { time };

const TITLE = 18;
/** Ticks for wavelengths on an axis that goes by frequency, from the red end: `axes` wants values that grow along it, so they are taken with a minus sign. */
const reversed = (at, ends, most) => ({ at: (v) => at(-v), ticks: even(...ends, most).map(([v, words]) => [-v, words]) });
/** The same along the bottom, where `axes` goes from left to right. */
const backwards = (...of) => (({ at, ticks }) => ({ at, ticks: ticks.reverse() }))(reversed(...of));
/** Where everything goes: the crystal, its matching, and the large picture. Beside each other if there is room, or the first two in a row above it. */
export function layout({ w, h, room = 0, head = 0 }) {
  const top = head ? head + 6 : 6;
  const free = h - top - (room ? room + 6 : 6);
  if (w > 1.3 * free && w > 560) {
    const side = max(190, min(0.32 * w, 330));
    const upper = 0.56 * free;
    return { crystal: [10, top, side, upper], match: [10, top + upper + 6, side, free - upper - 6], main: [side + 22, top, w - side - 32, free] };
  }
  const strip = min(max(0.26 * free, 92), 150);
  const left = 0.58 * (w - 16);
  return { crystal: [8, top, left, strip], match: [8 + left + 8, top, w - left - 24, strip], main: [8, top + strip + 8, w - 16, free - strip - 8] };
}
const small = (c, theme) => {
  c.font = `12px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "left";
};
const title = (c, theme, words, [x, y, w]) => {
  small(c, theme);
  while (words && c.measureText(words).width > w) words = words.replace(/[, ]*[^, ]+$/, "");
  c.fillText(words, x, y + 12);
};

// --- the crystal ------------------------------------------------------------------------------------------------------------------------
/** The crystal from above, with its optic axis or its poling, the laser from the left, and the pairs. Angles of the light outside are drawn six times as large. */
function crystal(c, { frame, params: p, theme, t, hands, keep }, box) {
  const [x, y, w, h] = box;
  const { told } = frame;
  const { crystal: name } = SOURCES[p.source];
  title(c, theme, `${{ bbo: "BBO", kdp: "KDP", ktp: "KTP", mgln: "LiNbO₃" }[name]}, ${p.length < 10 ? p.length.toFixed(1) : round(p.length)} mm`, box);
  const [cx, cy] = [x + 0.42 * w, y + TITLE + (h - TITLE) / 2];
  const wide = min(0.34 * w, 26 + 40 * sqrt(p.length / 10));
  const tall = min(0.62 * (h - TITLE), 0.6 * w);
  c.save();
  c.beginPath();
  c.rect(x, y + TITLE - 2, w, h - TITLE + 2);
  c.clip();
  // The laser, whose colour is always bluer than its pairs
  const pump = ink(hue(1).map((v) => v * 0.9));
  const pulses = pulsed(p);
  if (pulses) {
    polyline(c, [[x, cy], [x + w, cy]], ink(hue(1), 0.3), 2);
    for (let i = 0; i < 9; i++) {
      const at = x + (((i / 9 + 0.05 * t / max(p.rate, 1)) % 1) + 1) % 1 * w;
      disc(c, at, cy, 3.2, pump);
    }
  } else polyline(c, [[x, cy], [x + w, cy]], pump, 2.6);
  // The pairs
  const out = [cx + wide / 2, cy];
  const long = x + w - out[0];
  if (told.matched) {
    const band = bandOf(p, told.signal);
    const place = (l) => (2 * (p.pump / l - band[0])) / (band[1] - band[0]) - 1;
    const lean = max(min(6 * told.angle * DEGREE, 0.6), told.angle ? 0.1 : 0.05);
    [[told.signal, -1], [told.idler, 1]].forEach(([l, side]) => {
      const u = max(-1, min(1, place(l)));
      const colour = hue(u);
      const [ex, ey] = [out[0] + long, out[1] + side * long * lean];
      const g = c.createLinearGradient(...out, ex, ey);
      g.addColorStop(0, ink(colour, 0.75));
      g.addColorStop(1, ink(colour, 0.12));
      c.beginPath();
      c.moveTo(...out);
      c.lineTo(ex, ey - 0.09 * long);
      c.lineTo(ex, ey + 0.09 * long);
      c.closePath();
      c.fillStyle = g;
      c.fill();
    });
  }
  // The block
  c.fillStyle = theme.sheer(0.55);
  c.fillRect(cx - wide / 2, cy - tall / 2, wide, tall);
  c.fillStyle = theme.veil(0.1);
  c.fillRect(cx - wide / 2, cy - tall / 2, wide, tall);
  c.save();
  c.beginPath();
  c.rect(cx - wide / 2, cy - tall / 2, wide, tall);
  c.clip();
  if (poled(p)) {
    const [low, high] = limitsOf("period")(p);
    const n = round(12 - (4 * (p.period - low)) / (high - low));
    const one = wide / n;
    for (let i = 0; i < n; i++) {
      const left = cx - wide / 2 + i * one;
      if (i % 2) {
        c.fillStyle = theme.veil(0.14);
        c.fillRect(left, cy - tall / 2, one, tall);
      }
      const [mid, up] = [left + one / 2, i % 2 ? 1 : -1];
      for (const at of [-0.3, 0.3]) {
        const m = cy + at * tall;
        polyline(c, [[mid, m - 6 * up], [mid, m + 6 * up]], theme.soft, 1.2);
        polyline(c, [[mid - 2.5, m + 2.5 * up], [mid, m + 6 * up], [mid + 2.5, m + 2.5 * up]], theme.soft, 1.2);
      }
    }
  } else {
    const a = p.angle * DEGREE;
    const far = wide + tall;
    const step = 11;
    for (let k = -far; k <= far; k += step) {
      const [ox, oy] = [cx - k * sin(a), cy - k * cos(a)];
      polyline(c, [[ox - far * cos(a), oy + far * sin(a)], [ox + far * cos(a), oy - far * sin(a)]], theme.veil(0.28), 1);
    }
  }
  c.restore();
  polyline(c, [[cx - wide / 2, cy - tall / 2], [cx + wide / 2, cy - tall / 2], [cx + wide / 2, cy + tall / 2], [cx - wide / 2, cy + tall / 2], [cx - wide / 2, cy - tall / 2]],
    keep.turning ? theme.strong : theme.soft, 1.5);
  if (!poled(p)) {
    const a = p.angle * DEGREE;
    const r = 0.52 * min(tall, 1.6 * wide);
    polyline(c, [[cx - r * cos(a), cy + r * sin(a)], [cx + r * cos(a), cy - r * sin(a)]], theme.strong, 2.2);
    polyline(c, Array.from({ length: 13 }, (_, i) => [cx + 0.55 * r * cos((a * i) / 12), cy - 0.55 * r * sin((a * i) / 12)]), theme.strong, 1.2);
  }
  c.restore();
  small(c, theme);
  c.fillStyle = theme.ink;
  c.textAlign = "center";
  const words = poled(p) ? `${p.period.toFixed(2)} µm, ${p.temperature.toFixed(0)} °C` : `optic axis at ${p.angle.toFixed(2)}°`;
  if (tall / 2 + 16 < (h - TITLE) / 2 + 8) c.fillText(words, min(max(cx, x + c.measureText(words).width / 2), x + w), cy + tall / 2 + 14);
  if (hands && !poled(p) && w > 220) {
    c.fillStyle = theme.soft;
    c.textAlign = "right";
    c.fillText("drag to turn", x + w, y + 12);
  }
}

/** sin²x/x² with a mark where the crystal is for equal colours straight ahead, and the arrows that should close. */
function match(c, { frame, params: p, theme }, box) {
  const [x, y, w, h] = box;
  const { told } = frame;
  title(c, theme, w > 230 ? "Matching, for equal colours straight ahead" : "Matching", box);
  const low = h < 150;
  const [top, base] = [y + TITLE + 6, y + h - (low ? 14 : 26)];
  const arrows = low ? 0 : 0.34 * (base - top);
  const reach = 4 * PI;
  const xOf = (v) => x + w / 2 + (v / reach) * (w / 2 - 4);
  const yOf = (v) => base - v * (base - top - arrows - 4);
  polyline(c, [[x, base], [x + w, base]], theme.rule, 1);
  const curve = (v) => (abs(v) < 1e-6 ? 1 : p.profile === "gauss" && poled(p) ? exp((-v * v) / 3) : (sin(v) / v) ** 2);
  polyline(c, Array.from({ length: 161 }, (_, i) => {
    const v = ((2 * i) / 160 - 1) * reach;
    return [xOf(v), yOf(curve(v))];
  }), theme.soft, 1.6);
  const off = abs(told.lag) > reach;
  const at = max(-reach, min(reach, told.lag));
  if (off) {
    const s = Math.sign(at);
    polyline(c, [[xOf(at) - 9 * s, base - 10], [xOf(at) - 2 * s, base - 5], [xOf(at) - 9 * s, base]], theme.strong, 2);
  } else {
    polyline(c, [[xOf(at), base], [xOf(at), yOf(curve(at))]], theme.strong, 1.5);
    disc(c, xOf(at), yOf(curve(at)), 5, theme.strong, theme.paper, 1.5);
  }
  small(c, theme);
  c.textAlign = "center";
  if (!low) c.fillText(w > 230 ? "Δk · half the length" : "Δk · L/2", x + w / 2, base + 24);
  for (const [v, words] of [[-2 * PI, "−2π"], [0, "0"], [2 * PI, "2π"]]) c.fillText(words, xOf(v), base + 12);
  if (!arrows) return;
  // The wave vectors, end to end. Their difference is far too small to see, so it is drawn as large as its phase
  const line = [top + 8, top + 22];
  const [from, to] = [x + 6, x + w - 52];
  const gap = max(-26, min(26, told.lag * 3));
  const arrow = (a, b, v, colour) => {
    polyline(c, [[a, v], [b, v]], colour, 2.4);
    polyline(c, [[b - 6, v - 4], [b, v], [b - 6, v + 4]], colour, 2.4);
  };
  arrow(from, to, line[0], ink(hue(1)));
  const part = poled(p) ? 0.1 : 0;
  const end = to - gap;
  const mid = from + ((end - from) * (1 - part)) / 2;
  const third = from + (end - from) * (1 - part);
  arrow(from, mid, line[1], ink(hue(0.15)));
  arrow(mid, third, line[1], ink(hue(-0.15)));
  if (part) arrow(third, end, line[1], theme.soft);
  if (abs(gap) > 1.5) {
    c.fillStyle = theme.veil(0.22);
    c.fillRect(min(to, end), line[0] - 7, abs(gap), line[1] - line[0] + 14);
    c.fillStyle = theme.ink;
    c.textAlign = "left";
    c.fillText("Δk", max(to, end) + 4, (line[0] + line[1]) / 2 + 4);
  }
}

// --- what the camera sees ---------------------------------------------------------------------------------------------------------------
/** A square as large as fits, with `under` points left below it and `beside` to its left. */
function squareIn([x, y, w, h], { beside = 8, under = 34, over = TITLE } = {}) {
  const side = max(40, min(w - beside - 6, h - over - under));
  return [x + beside + (w - beside - 6 - side) / 2, y + over + (h - over - under - side) / 2, side];
}
function colourBar(c, theme, p, [low, high], [x, y, w]) {
  const n = 60;
  for (let i = 0; i < n; i++) {
    c.fillStyle = ink(hue(1 - (2 * (i + 0.5)) / n));
    c.fillRect(x + (i * w) / n, y, w / n + 0.6, 7);
  }
  small(c, theme);
  const share = (u) => high - (high - low) * u;
  let last = -Infinity;
  for (const [u, side] of [[0, "left"], [0.5, "center"], [1, "right"]]) {
    c.textAlign = side;
    const words = nm(p.pump / share(u)).replace(".0 nm", " nm");
    const wide = c.measureText(words).width;
    const from = x + u * w - { left: 0, center: wide / 2, right: wide }[side];
    if (from < last + 6) continue;
    c.fillText(words, x + u * w, y + 19);
    last = from + wide;
  }
}
function rings(c, { frame, params: p, theme, t, keep, still }, box) {
  const { seen, shots, kinds, latest, landed } = frame;
  const [x, y, side] = squareIn(box);
  const long = p.exposure === "long";
  title(c, theme, `What a camera far behind the crystal sees, ${seen.wide}° to each side`, box);
  const two = seen.kinds.length === 2;
  const apart = p.paint === "polarisation" && two;
  const pair = theme.apart.slice(0, 2).map((v) => bytes(v));
  // What counts as bright: for a long exposure its brightest point, and for single photons what a point of the picture would have on average, or a single one
  const top = long ? 0.55 * seen.top || 1 : max(1, (3 * landed) / 4000);
  pixels(c, {
    width: seen.n, height: seen.n, at: [x, y, side, side], smooth: long, keep: (keep.camera ??= {}), key: long ? `${frame.id} ${p.paint} ${theme.name}` : null,
    fill: (data) => {
      for (let i = 0; i < seen.n ** 2; i++) {
        for (let k = 0; k < 3; k++) {
          const v = apart ? pair[0][k] * (long ? seen.signal[i] : kinds[0][i]) + pair[1][k] * (long ? seen.idler[i] : kinds[1][i]) : (long ? seen.rgb : shots)[3 * i + k];
          data[4 * i + k] = byte(1.25 * (1 - exp((-1.6 * v) / top)));
        }
        data[4 * i + 3] = 255;
      }
    },
  });
  c.strokeStyle = theme.rule;
  c.lineWidth = 1;
  c.strokeRect(x, y, side, side);
  const at = (u, v) => [x + ((u + 1) / 2) * side, y + ((1 - v) / 2) * side];
  c.save();
  c.beginPath();
  c.rect(x, y, side, side);
  c.clip();
  const [mx, my] = at(0, 0);
  for (const [a, b] of [[1, 0], [0, 1]]) for (const s of [-1, 1]) polyline(c, [[mx + 3 * s * a, my + 3 * s * b], [mx + 7 * s * a, my + 7 * s * b]], NIGHT.white, 1);
  const age = (it) => (still ? 0.35 : (t - it.n) / p.rate);
  for (const it of still ? latest.slice(-1) : latest) {
    const a = max(0, 1 - age(it) / 1.6);
    if (!a) continue;
    const [one, other] = [at(it.x, it.y), at(it.X, it.Y)];
    polyline(c, [one, other], NIGHT.white, 1.1 * a, [3, 4]);
    const [low, high] = bandOf(p, frame.told.signal);
    [[one, it.share], [other, 1 - it.share]].forEach(([q, share], k) => {
      const colour = apart ? pair[k] : hue(((share - low) / (high - low)) * 2 - 1);
      disc(c, ...q, 5.5, ink(colour, a), `rgb(255 255 255 / ${a})`, 1.5);
    });
  }
  c.restore();
  if (apart) {
    small(c, theme);
    let left = x;
    pair.forEach((rgb, k) => {
      disc(c, left + 5, y + side + 12, 5, ink(rgb));
      const words = [`Signal, ${poles(p)[0]}`, `idler, ${poles(p)[1]}`][k];
      c.fillStyle = theme.ink;
      c.fillText(words, left + 14, y + side + 16);
      left += c.measureText(words).width + 28;
    });
  } else colourBar(c, theme, p, bandOf(p, frame.told.signal), [x, y + side + 7, side]);
}
/** What the polarisations of signal and idler are called. */
export const poles = (p) => (typeOf(p) === "II" ? (poled(p) ? ["horizontal", "vertical"] : ["extraordinary", "ordinary"]) : typeOf(p) === "I" ? ["ordinary", "ordinary"] : ["vertical", "vertical"]);

// --- colours ----------------------------------------------------------------------------------------------------------------------------
/** Where the three pictures that share the axis of colours are. */
function rows([x, y, w, h]) {
  const left = 46;
  const under = 32;
  const [top, tall] = [y + TITLE + 2, h - TITLE - under - 2];
  const free = w - left - 14;
  const wide = free > 380 ? [0.42, 0.42, 0.16] : [0.5, 0.5, 0];
  const gap = 12;
  const line = wide[2] ? free * wide[2] - gap : 0;
  const one = (free - line - (line ? 2 : 1) * gap) / 2;
  return { map: [x + left, top, one, tall], fan: [x + left + one + gap, top, one, tall], line: line ? [x + left + 2 * (one + gap), top, line, tall] : null };
}
export const KNOBS = { angle: ["Angle of the optic axis", (v) => `${+v.toFixed(2)}°`], temperature: ["Temperature / °C", (v) => String(round(v))], period: ["Poling period / µm", (v) => String(+v.toFixed(3))] };
function tuning(c, { frame, params: p, theme, keep }, box) {
  const it = frame.tuning;
  const at = rows(box);
  const band = bandOf({ ...p, filter: NONE });
  const colour = (j) => {
    const share = 0.5 + it.reach * (1 - (2 * (j + 0.5)) / it.rows);
    return hue(((share - band[0]) / (band[1] - band[0])) * 2 - 1);
  };
  // On a small stretch of the spectrum all would be green, so the hues are stretched with it
  const stretched = (j) => hue(1 - (2 * (j + 0.5)) / it.rows);
  const tone = it.reach < 0.1 ? stretched : colour;
  const show = (data, box2, key) => pixels(c, {
    width: it.columns, height: it.rows, at: box2, keep: (keep[key] ??= {}), key: `${frame.id} ${theme.name}`,
    fill: (out) => {
      for (let j = 0; j < it.rows; j++) {
        const rgb = tone(j);
        for (let i = 0; i < it.columns; i++) {
          const v = 1.3 * (1 - exp(-2.2 * data[j * it.columns + i]));
          const m = 4 * (j * it.columns + i);
          for (let k = 0; k < 3; k++) out[m + k] = byte(1.6 * v * rgb[k]);
          out[m + 3] = 255;
        }
      }
    },
  });
  show(it.map, at.map, "map");
  show(it.fan, at.fan, "fan");
  small(c, theme);
  c.fillText(at.map[2] < 190 ? "Straight ahead" : "Colours straight ahead, as it is tuned", at.map[0], box[1] + 12);
  c.fillText(at.map[2] < 190 ? "To the sides" : "Colours at each angle, as it is now", at.fan[0], box[1] + 12);
  const [, y, , h] = at.map;
  const yOf = (l) => y + (0.5 - (p.pump / l - 0.5) / (2 * it.reach)) * h;
  const ends = [p.pump / (0.5 + it.reach), p.pump / (0.5 - it.reach)];
  const [name, words] = KNOBS[it.knob];
  const xOf = (v) => at.map[0] + ((v - it.from) / (it.to - it.from)) * at.map[2];
  axes(c, theme, at.map, {
    bottom: { at: xOf, ticks: even(it.from, it.to, 4).map(([v]) => [v, words(v)]), name },
    left: { ...reversed(yOf, ends, 7), name: "Wavelength / nm" },
  });
  axes(c, theme, at.fan, {
    bottom: { at: (v) => at.fan[0] + (0.5 + v / (2 * it.most)) * at.fan[2], ticks: even(-it.most, it.most, 4).map(([v, s]) => [v, `${s}°`]), name: "Angle outside the crystal" },
  });
  const now = p[it.knob];
  if (now >= it.from - 1e-9 && now <= it.to + 1e-9) {
    const x = xOf(now);
    polyline(c, [[x, y], [x, y + h]], NIGHT.white, 1.4);
    disc(c, x, y + h, 5, NIGHT.white, NIGHT.black, 1.5);
  }
  if (!at.line) return;
  const [lx, ly, lw, lh] = at.line;
  small(c, theme);
  c.fillText("Now, ahead", lx, box[1] + 12);
  c.strokeStyle = theme.rule;
  c.strokeRect(lx, ly, lw, lh);
  const top = max(...it.line, 0.02);
  it.line.forEach((v, j) => {
    c.fillStyle = ink(tone(j));
    c.fillRect(lx, ly + (j * lh) / it.rows, (0.94 * lw * v) / top, lh / it.rows + 0.5);
  });
}

// --- the joint spectrum -----------------------------------------------------------------------------------------------------------------
function none(c, theme, p, box, words) {
  const [x, y, w, h] = box;
  c.font = `15px ${SANS}`;
  c.fillStyle = theme.ink;
  c.textAlign = "center";
  const lines = [];
  for (const word of words.split(" ")) {
    const last = lines.at(-1);
    if (last && c.measureText(`${last} ${word}`).width < min(w - 20, 420)) lines[lines.length - 1] = `${last} ${word}`;
    else lines.push(word);
  }
  lines.forEach((line, i) => c.fillText(line, x + w / 2, y + h / 2 + (i - lines.length / 2) * 21 + 10));
}
const LOST = "Nothing comes out here: no two colours that add up to the laser's keep in step with it. Turn the crystal, or press “Match it”.";
/** The square on the left, or on top, and two charts. */
function split([x, y, w, h], share = 0.6) {
  if (w > 1.25 * h) {
    const left = min(share * w, h + 30);
    const each = h / 2 - 6;
    return { big: [x, y, left, h], one: [x + left + 14, y, w - left - 14, each], two: [x + left + 14, y + each + 12, w - left - 14, each] };
  }
  const upper = min(0.62 * h, w);
  const each = w / 2 - 8;
  return { big: [x, y, w, upper], one: [x, y + upper + 8, each, h - upper - 8], two: [x + each + 16, y + upper + 8, each, h - upper - 8] };
}
const inner = ([x, y, w, h], { left = 34, under = 30, over = TITLE + 2 } = {}) => [x + left, y + over, max(20, w - left - 8), max(20, h - over - under)];

function joint(c, { frame, params: p, theme, keep }, box) {
  const { joint: f, dip, dots } = frame;
  if (!f) return none(c, theme, p, box, LOST);
  const at = split(box);
  title(c, theme, "The colours of both photons, pair by pair", at.big);
  const [x, y, side] = squareIn(at.big, { beside: 50, under: 34, over: TITLE + 26 });
  const n = f.n;
  const top = max(...f.f.map(abs));
  pixels(c, {
    width: n, height: n, at: [x, y, side, side], keep: (keep.joint ??= {}), key: `${frame.id} ${theme.name}`,
    fill: (data) => {
      const [plus, minus] = [phaseColour(1, 0), phaseColour(-1, 0)];
      for (let a = 0; a < n; a++) for (let b = 0; b < n; b++) {
        const v = f.f[a * n + b] / top; // signal across, idler up
        const m = 4 * ((n - 1 - b) * n + a);
        const s = min(1, 1.15 * abs(v)) ** 1.5;
        const rgb = v < 0 ? minus : plus;
        for (let k = 0; k < 3; k++) data[m + k] = byte(theme.ground[k] * (1 - s) + rgb[k] * theme.look.strength * s);
        data[m + 3] = 255;
      }
    },
  });
  c.globalAlpha = 0.6;
  for (const [u, v] of dots) disc(c, x + u * side, y + (1 - v) * side, 1, theme.strong);
  c.globalAlpha = 1;
  const step = f.step;
  const wave = (w) => (2 * PI * 299.792458) / w;
  const ends = (list) => [wave(list[n - 1] + step / 2), wave(list[0] - step / 2)];
  const place = (list) => (l) => ((wave(1) / l - list[0]) / step + 0.5) / n;
  axes(c, theme, [x, y, side, side], {
    bottom: { ...backwards((l) => x + place(f.s)(l) * side, ends(f.s), 4), name: "Signal / nm" },
    left: { ...reversed((l) => y + (1 - place(f.i)(l)) * side, ends(f.i), 5), name: "Idler / nm" },
  });
  // What each photon has by itself
  const [sums, others] = [new Float64Array(n), new Float64Array(n)];
  f.f.forEach((v, i) => {
    sums[floor(i / n)] += v * v;
    others[i % n] += v * v;
  });
  const [a, b] = [max(...sums), max(...others)];
  polyline(c, [...sums].map((v, i) => [x + ((i + 0.5) * side) / n, y - 3 - (20 * v) / a]), theme.soft, 1.4);
  if (x + side + 26 < at.big[0] + at.big[2]) polyline(c, [...others].map((v, i) => [x + side + 3 + (20 * v) / b, y + side - ((i + 0.5) * side) / n]), theme.soft, 1.4);

  // Schmidt's sum
  title(c, theme, at.one[2] < 210 ? "What it is made of" : "Products of two shapes that it is made of", at.one);
  const [bx, by, bw, bh] = inner(at.one);
  if (f.weights) {
    const all = f.weights.length;
    axes(c, theme, [bx, by, bw, bh], { left: { at: (v) => by + bh * (1 - v), ticks: [[0, "0"], [0.5, "½"], [1, "1"]] } });
    f.weights.forEach((v, i) => {
      c.fillStyle = theme.bar;
      c.fillRect(bx + ((i + 0.2) * bw) / all, by + bh * (1 - v), (0.6 * bw) / all, bh * v);
    });
    small(c, theme);
    c.textAlign = "center";
    c.fillText(`purity of one photon ${percent(f.pure)}`, bx + bw / 2, by + bh + 18);
  } else none(c, theme, p, [bx - 20, by, bw + 20, bh], pulsed(p) ? (f.pure > 0.5 ? `Mostly one, with a purity of ${percent(f.pure)}` : f.pure ? `Some ${round(1 / f.pure)} that count` : "A great many, all small") : "Endlessly many: a laser of one colour ties the two photons' colours together");

  title(c, theme, at.two[2] < 210 ? "At a half mirror" : "At a half mirror: how often they part", at.two);
  const [dx, dy, dw, dh] = inner(at.two);
  const big = dip.reach >= 1000;
  axes(c, theme, [dx, dy, dw, dh], {
    left: { at: (v) => dy + dh * (1 - v), ticks: [[0, "0"], [0.5, "½"], [1, "1"]] },
    bottom: { at: (v) => dx + (0.5 + v / (2 * dip.reach)) * dw, ticks: even(-dip.reach, dip.reach, 4).map(([v]) => [v, signed(big ? v / 1000 : v, big && v % 1000 ? 1 : 0)]), name: big ? "Signal held back / ps" : "Signal held back / fs" },
  });
  polyline(c, [...dip.curve].map((v, i) => [dx + (i * dw) / (dip.curve.length - 1), dy + dh * (1 - v)]), theme.strong, 1.8);
}

// --- polarisations ----------------------------------------------------------------------------------------------------------------------
function twins(c, { frame, params: p, theme }, box) {
  const { twins: it, each, bin } = frame;
  if (typeOf(p) !== "II") return none(c, theme, p, box, "In types 0 and I both photons always have the same polarisation, so there is nothing to entangle in it. Pick a crystal of type II.");
  if (!it) return none(c, theme, p, box, LOST);
  const tall = box[2] <= 1.15 * box[3];
  const [x, y, w, h] = box;
  const one = tall ? [x, y, w, 0.44 * h] : [x, y, w / 2 - 10, h];
  const two = tall ? [x, y + 0.44 * h + 10, w, 0.56 * h - 10] : [x + w / 2 + 6, y, w / 2 - 6, h];
  const [red, blue] = theme.apart;
  title(c, theme, "Who comes first: left photon against right one", one);
  const [ax, ay, aw, ah] = inner(one, { left: 10, over: TITLE + 22 });
  const { reach, one: first, other } = it.arrivals;
  const ps = reach >= 1500;
  axes(c, theme, [ax, ay, aw, ah], {
    bottom: { at: (v) => ax + (0.5 + v / (2 * reach)) * aw, ticks: even(-reach, reach, 4).map(([v]) => [v, signed(ps ? v / 1000 : v, ps && abs(v) % 1000 ? 1 : 0)]), name: ps ? "Left later than right / ps" : "Left later than right / fs" },
  });
  const words = poles(p).map((v) => v[0].toUpperCase());
  [[first, red, `left ${words[0]}, right ${words[1]}`], [other, blue, `left ${words[1]}, right ${words[0]}`]].forEach(([list, colour, name], k) => {
    const points = [...list].map((v, i) => [ax + (i * aw) / (list.length - 1), ay + ah * (1 - 0.9 * v)]);
    c.beginPath();
    c.moveTo(ax, ay + ah);
    for (const q of points) c.lineTo(...q);
    c.lineTo(ax + aw, ay + ah);
    c.closePath();
    c.globalAlpha = 0.32;
    c.fillStyle = colour;
    c.fill();
    c.globalAlpha = 1;
    polyline(c, points, colour, k ? 1.6 : 2.4, k ? [6, 4] : []);
    small(c, theme);
    disc(c, ax + 6 + k * (aw / 2), one[1] + TITLE + 9, 4.5, colour);
    c.fillStyle = theme.ink;
    c.fillText(name, ax + 15 + k * (aw / 2), one[1] + TITLE + 13);
  });

  title(c, theme, `Both pass, with the left polariser at ${round(p.polariser)}°`, two);
  const [bx, by, bw, bh] = inner(two, { left: 38 });
  const xOf = (v) => bx + (v / 180) * bw;
  const yOf = (v) => by + bh * (1 - v / 0.55);
  axes(c, theme, [bx, by, bw, bh], {
    left: { at: yOf, ticks: [[0, "0"], [0.25, "¼"], [0.5, "½"]] },
    bottom: { at: xOf, ticks: [0, 45, 90, 135, 180].map((v) => [v, `${v}°`]), name: "Right polariser" },
  });
  const line = (alike) => Array.from({ length: 91 }, (_, i) => [xOf(2 * i), yOf(bothPass(p.polariser * DEGREE, 2 * i * DEGREE, alike))]);
  polyline(c, line(1), theme.rule, 1.3, [5, 5]);
  polyline(c, line(it.alike), theme.soft, 1.6);
  polyline(c, [[xOf((180 * bin) / (ANGLES - 1)), by], [xOf((180 * bin) / (ANGLES - 1)), by + bh]], theme.rule, 1);
  each.forEach(([all, both], i) => {
    if (!all) return;
    const v = both / all;
    const mean = (both + 1) / (all + 2);
    const error = sqrt((mean * (1 - mean)) / (all + 3));
    const at = xOf((180 * i) / (ANGLES - 1));
    polyline(c, [[at, yOf(min(v + error, 0.55))], [at, yOf(max(v - error, 0))]], theme.strong, 1.3);
    disc(c, at, yOf(min(v, 0.55)), i === bin ? 4.5 : 2.8, theme.strong);
  });
}

export function draw(c, state) {
  const at = layout(state);
  crystal(c, state, at.crystal);
  match(c, state, at.match);
  ({ rings, tuning, joint, twins })[state.params.show](c, state, at.main);
}

// --- by hand ----------------------------------------------------------------------------------------------------------------------------
const inside = ([x, y, w, h], q, more = 0) => q.x >= x - more && q.x <= x + w + more && q.y >= y - more && q.y <= y + h + more;
const pick = (state, q) => {
  const { tuning: it } = state.frame;
  const [x, , w] = rows(layout(state).main).map;
  const v = it.from + min(1, max(0, (q.x - x) / w)) * (it.to - it.from);
  return { [it.knob]: v };
};
const done = (_, { keep }) => {
  const had = Boolean(keep.turning || keep.tuning);
  keep.turning = null;
  keep.tuning = false;
  return had;
};
export const hand = gentle({
  down(q, state, view) {
    const at = layout(state);
    const p = state.params;
    if (!poled(p) && inside(at.crystal, q)) {
      state.keep.turning = { from: q, angle: p.angle };
      return true;
    }
    if (p.show === "tuning" && inside(rows(at.main).map, q, 6)) {
      state.keep.tuning = true;
      view.set(pick(state, q));
      return true;
    }
    return false;
  },
  move(q, state, view) {
    const { turning, tuning: on } = state.keep;
    if (turning) view.set({ angle: round(100 * (turning.angle + ((q.x - turning.from.x) - (q.y - turning.from.y)) / 40)) / 100 });
    else if (on) view.set(pick(state, q));
    return Boolean(turning || on);
  },
  up: done,
  cancel: done,
}, { takes: (q, state) => state.params.show === "tuning" && inside(rows(layout(state).main).map, q, 6) });
