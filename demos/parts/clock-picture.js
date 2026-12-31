// The picture of parts/clock-schemes.js: space upwards and time to the right, painted with what clocks read. Colour is the phase of a clock, as
// everywhere here, and each thin line across is a tick. Higher up the ticks come faster, so they fan out. The one clock's paths run
// through that, bright, with a dial at the present moment. Beside it stands the fringe that comes out if the paths are joined now, and
// below it how strong that is at any time.

import { axes, even } from "../kit/axes.js";
import { phaseColour, tabled, wheel } from "../kit/colour.js";
import { SANS, disc, pixels, polyline } from "../kit/draw.js";
import { chance, ofThree } from "./clock-schemes.js";

const TURN = 2 * Math.PI;
const TICKS = 9; // turns of colour across the picture, for a clock at the bottom
const [LOW, TALL] = [-0.13, 1.26]; // the heights in the picture, where 0 and 1 are the lowest path and the highest
const HUES = Array(512);
tabled(() => { for (let i = 0; i < 512; i++) HUES[i] = phaseColour(Math.cos((TURN * i) / 512), Math.sin((TURN * i) / 512)); });
const hue = (turns) => HUES[Math.floor((turns - Math.floor(turns)) * 512) & 511];
const ENCODED = Uint8ClampedArray.from({ length: 1025 }, (_, i) => 255 * (i / 1024 <= 0.0031308 ? (12.92 * i) / 1024 : 1.055 * (i / 1024) ** (1 / 2.4) - 0.055));
const encode = (v) => ENCODED[Math.round(1024 * Math.min(Math.max(v, 0), 1))];

/** How many times larger than it is a lead has to be drawn to show: 1 where it is large anyway. */
export function enlarged({ scheme, last, turns, end }) {
  const most = scheme === "falling" ? (turns * end) / 2 : scheme === "twin" ? turns * end : Math.abs(last);
  if (!most || most > 0.6) return 1;
  const by = 1.5 / most;
  const p = 10 ** Math.floor(Math.log10(by));
  return p * [5, 2, 1].find((m) => m * p <= by);
}

/** What is painted for a frame: the lead of a clock at rest at height z and time s, and the paths, each with its place and reading at s. All leads are as drawn. */
export function scene(frame, seen) {
  const { scheme, turns, end, start, apex, route } = frame;
  const by = enlarged(frame);
  const own = seen === "clock";
  const full = by * turns * end; // the lead across the whole picture
  const even = (s) => TICKS * s;
  if (scheme === "falling") {
    const [from, top] = [start / end, apex / end];
    const gap = 0.3;
    const across = full / gap; // for the whole height, since the two paths are only a part of it apart
    const z = own ? () => 0.35 : (s) => 0.7 * 4 * s * (1 - s);
    // Along with the clock nothing pulls, and it is the flash that starts it that comes to one place later than to the other.
    const late = own ? (full * (from - top)) / TICKS : 0;
    return {
      by, ground: (at, s) => (own ? 0 : across * s * at),
      paths: [0, 1].map((i) => ({ z: (s) => z(s) + i * gap, reads: (s) => even(s - from) + (i ? full * (own ? top - from : s - from) : 0), from: from + i * late })),
      flash: { at: from, lean: late / gap, middle: 0.35 },
    };
  }
  if (scheme === "twin") {
    const swing = (s) => (s < 0.25 ? 4 * s : s < 0.75 ? 2 - 4 * s : 4 * s - 4);
    const one = route === "one";
    const places = one ? [() => 0.5, (s) => 0.5 + 0.46 * swing(s)] : [(s) => Math.max(0, 2 * s - 1), (s) => Math.min(1, 2 * s)];
    const slow = one ? [() => 0, (s) => s] : [(s) => Math.max(0, s - 0.5), (s) => Math.min(0.5, s)]; // time spent on the way
    return { by, ground: () => 0, paths: places.map((z, i) => ({ z, reads: (s) => even(s) - full * slow[i](s) })) };
  }
  if (scheme === "three") {
    // As a flash shows them that goes off once in every beat of the two lower places: what is left is the bend.
    const bend = (z) => (z <= 0 ? 0 : z * (2 * z - 1));
    return { by, ground: (z, s) => -full * s * bend(z), paths: [0, 0.5, 1].map((z) => ({ z: () => z, reads: (s) => even(s) - full * s * bend(z) })) };
  }
  // From the clock, its own time runs evenly, and what is lower is behind.
  const shift = own ? 1 : 0;
  return { by, ground: (z, s) => full * s * (z - shift), paths: [0, 1].map((z) => ({ z: () => z, reads: (s) => even(s) + full * s * (z - shift) })) };
}

/** The whole time at once, as it looks once it is past and, dimmer and with only a hint of the paths, before. */
function paint({ ground, paths, flash }, { width, height, theme, bare }) {
  const { ground: paper, light } = theme;
  const [lit, dim] = [new Uint8ClampedArray(4 * width * height), new Uint8ClampedArray(4 * width * height)];
  const thick = 0.022;
  const put = (out, q, r, g, b, cover) => {
    const [stays, gain] = light ? [1 - Math.min(cover, 1), 0.85] : [1, 1];
    out[q] = encode(paper[0] * stays + gain * r);
    out[q + 1] = encode(paper[1] * stays + gain * g);
    out[q + 2] = encode(paper[2] * stays + gain * b);
    out[q + 3] = 255;
  };
  const gains = light ? [0.2, 0.55, 0.07, 0.16] : [0.075, 0.4, 0.025, 0.1];
  for (let i = 0; i < width; i++) {
    const s = (i + 0.5) / width;
    const now = bare ? [] : paths.map(({ z, reads, from = 0 }) => ({ z: z(s), colour: s >= from ? hue(reads(s)) : null }));
    for (let j = 0; j < height; j++) {
      const z = LOW + TALL * (1 - (j + 0.5) / height);
      const turns = TICKS * s + ground(z, s);
      let phase = turns - Math.floor(turns);
      if (phase > 0.5) phase--;
      const tick = Math.exp(-((phase / 0.045) ** 2));
      const colour = hue(turns);
      const q = 4 * (j * width + i);
      const far = gains[2] + gains[3] * tick;
      let [ahead, u, v, n] = [far, far * colour[0], far * colour[1], far * colour[2]];
      let cover = gains[0] + gains[1] * tick;
      let [r, g, b] = [cover * colour[0], cover * colour[1], cover * colour[2]];
      for (const { z: at, colour: own } of now) {
        const d = Math.abs(z - at) / thick;
        if (d > 9) continue;
        const [core, halo] = [Math.exp(-d * d), 0.35 * Math.exp(-d / 1.8)];
        const w = Math.min(core + halo, 1) * (own ? 1 : 0.55);
        const strength = own ? 0.55 * halo + core : 0.35 * core; // before the clock is started the path is grey
        const [x, y, blue] = own ?? (light ? [0.25, 0.25, 0.25] : [0.6, 0.6, 0.6]);
        [r, g, b] = [r * (1 - w) + x * strength, g * (1 - w) + y * strength, b * (1 - w) + blue * strength];
        cover = cover * (1 - w) + w;
        const hint = 0.22 * core; // of where the path goes on
        [ahead, u, v, n] = [ahead + hint, u + hint * x, v + hint * y, n + hint * blue];
      }
      put(dim, q, u, v, n, ahead);
      if (flash) {
        const d = (s - flash.at - flash.lean * (z - flash.middle)) / 0.004;
        const f = 0.8 * Math.exp(-d * d);
        const strong = light ? 0 : 1;
        [r, g, b] = [r * (1 - f) + strong * f, g * (1 - f) + strong * f, b * (1 - f) + strong * f];
        cover = cover * (1 - f) + f;
      }
      put(lit, q, r, g, b, cover);
    }
  }
  return { lit, dim };
}

/** A clock face, with a hand for each of its parts. `reads` is what the first one shows and `lead` how much of that is its lead. */
function face(c, theme, x, y, r, { reads, lead = 0, each = [1], hands = true, square = false }) {
  if (square) {
    c.fillStyle = theme.well;
    c.fillRect(x - 1.25 * r, y - 1.25 * r, 2.5 * r, 2.5 * r);
    c.strokeStyle = theme.strong;
    c.lineWidth = 1.5;
    c.strokeRect(x - 1.25 * r, y - 1.25 * r, 2.5 * r, 2.5 * r);
  }
  disc(c, x, y, r, theme.paper, theme.strong, 2);
  const at = (turns, long) => [x + Math.sin(TURN * turns) * r * long, y - Math.cos(TURN * turns) * r * long];
  for (let k = 0; k < 12; k++) polyline(c, [at(k / 12, 0.84), at(k / 12, 0.93)], theme.soft, 1);
  c.lineCap = "round";
  const shown = hands ? each.slice(0, 60) : [];
  for (const rate of shown) polyline(c, [[x, y], at(reads - lead + lead * rate, 0.72)], theme.strong, shown.length === 1 ? 2.5 : shown.length < 12 ? 1.6 : 1);
  c.lineCap = "butt";
  disc(c, x, y, Math.max(r * 0.09, 1.8), theme.strong);
}

const metres = (v) => (v >= 1000 ? `${+(v / 1000).toPrecision(3)} km` : v < 0.995 ? `${+(100 * v).toPrecision(3)} cm` : `${+v.toPrecision(3)} m`);
const NAMES = {
  held: "Held at two heights", falling: "Falling, and started on the way", twin: "One twin travels", three: "One clock in three places",
  photon: "A photon in two fibres", ion: "One ion, squeezed in its trap",
};
/** The setting that says how high the upper path is. */
const sides = { held: "height", photon: "rise" };

export function draw(c, { frame, params, w, h, theme, keep, still, room }) {
  const { scheme, t, end, upper, each } = frame;
  const [small, tiny] = [w < 620, w < 300]; // a tiny one has no words above it
  const pad = small ? 12 : Math.min(44, 0.035 * w);
  const bottom = h - 8 - room;
  const left = pad + (small ? 34 : 46);
  const band = small ? Math.max(30, 0.09 * w) : Math.min(0.1 * w, 110);
  const wide = w - left - pad - band - (small ? 10 : 22);
  const curve = bottom > 170; // in less there is room for the painting only
  const below = curve ? Math.max(Math.min((bottom - 30) * 0.24, 118), 34) : 0;
  const box = [left, 30, wide, Math.max(bottom - 30 - (curve ? below + 62 : 0), 20)];
  if (scheme === "ion") return trapped(c, { frame, theme, keep, box, band, below, small, tiny });
  const own = params.seen === "clock";
  const it = scene({ ...frame, route: params.route }, params.seen);
  const [x, y] = [(s) => box[0] + s * box[2], (z) => box[1] + (1 - (z - LOW) / TALL) * box[3]];
  const now = t / end;
  const light = scheme === "photon";

  const cells = [Math.min(Math.round(box[2] * (still ? 1.4 : 1)), 720), Math.min(Math.round(box[3] * (still ? 1.4 : 1)), 420)];
  const key = [scheme, params.seen, params.route, theme.name, wheel(), ...cells, frame.turns, frame.start, frame.end].join();
  if (keep.key !== key) {
    keep.key = key;
    keep.painted = paint(it, { width: cells[0], height: cells[1], theme, bare: light });
  }
  const { lit, dim } = keep.painted;
  keep.field ??= {};
  pixels(c, {
    width: cells[0], height: cells[1], at: box, keep: keep.field,
    fill: (out) => {
      const upTo = 4 * Math.round(now * cells[0]);
      for (let j = 0; j < cells[1]; j++) {
        const q = 4 * j * cells[0];
        out.set(lit.subarray(q, q + upTo), q);
        out.set(dim.subarray(q + upTo, q + 4 * cells[0]), q + upTo);
      }
      if (light) pulses(out, cells, frame, now, theme);
    },
  });
  c.strokeStyle = theme.line;
  c.lineWidth = 1;
  c.strokeRect(...box);

  // Words, outside the painting.
  c.font = `13px ${SANS}`;
  c.textBaseline = "alphabetic";
  c.textAlign = "left";
  c.fillStyle = theme.ink;
  if (!tiny) c.fillText(`${scheme === "twin" && params.route === "both" ? "Both travel, in turn" : NAMES[scheme]}${own && !small ? (scheme === "falling" ? ", seen falling along" : ", seen from the clock") : ""}`, left, 20);
  if (it.by > 1 && !tiny) {
    c.textAlign = "right";
    c.fillStyle = theme.soft;
    c.fillText(small ? `leads × ${it.by.toLocaleString("en-AU")}` : `Leads drawn ${it.by.toLocaleString("en-AU")} times too large`, left + wide, 20);
  }
  c.textAlign = "right";
  c.fillStyle = theme.soft;
  const mark = (words, z) => c.fillText(words, left - 6, y(z) + 4);
  if (sides[scheme]) {
    const up = params[sides[scheme]];
    mark(own ? "0" : metres(up), 1);
    mark(own ? `−${metres(up)}` : "0", 0);
  } else if (scheme === "three") [0, 1, 2].forEach((k) => mark(k ? `${+(k * params.apart).toPrecision(3)} km` : "0", k / 2));

  // The present: a line, and a dial on each path.
  polyline(c, [[x(now), box[1]], [x(now), box[1] + box[3]]], theme.veil(0.75), 1);
  if (!light) {
    const r = Math.max(Math.min(box[3] * (scheme === "three" ? 0.095 : 0.11), 30), 8);
    const within = (far) => Math.min(Math.max(x(now), left + far + 2), left + wide - far - 2);
    const placed = it.paths.map(({ z, reads, from = 0 }, i) => ({ z, reads: reads(now), hands: now >= from && upper > 0 && upper < 1, i }));
    if (own && scheme === "held") {
      face(c, theme, within(r), y(1), r, { reads: placed[1].reads });
      face(c, theme, within(r), y(0), r * 0.85, { reads: placed[0].reads, lead: placed[0].reads - placed[1].reads, each, hands: placed[0].hands, square: true });
    } else {
      const lap = placed.length === 2 && Math.abs(y(placed[0].z(now)) - y(placed[1].z(now))) < 2.1 * r; // where paths meet, the dials step aside
      for (const p of placed) {
        const dx = lap ? within(2.1 * r) + (p.i ? 1.08 : -1.08) * r : within(r);
        const dy = y(p.z(Math.min(Math.max((dx - left) / wide, 0), 1))); // at the edges too it sits on its path
        face(c, theme, dx, dy, r, { reads: p.reads, lead: p.i === placed.length - 1 ? p.reads - placed[0].reads : 0, each: p.i ? each : [1], hands: p.hands });
      }
    }
  }
  beside(c, theme, frame, [left + wide + (small ? 8 : 20), box[1], band, box[3]], keep, small);
  if (curve) under(c, theme, frame, [left, box[1] + box[3] + 24, wide, below], x, now, small);
}

const PULSE = 0.05; // of the picture's width, for the width of a photon's pulse
/** The photon, in both fibres at once: a pulse whose colours are the waves in it. The upper one is ahead by what the time up there gained. */
function pulses(out, [width, height], { ahead, width: long, cycles }, now, { ground, light }) {
  [0, 1].forEach((z) => {
    const row = height * (1 - (z - LOW) / TALL);
    const middle = now + z * (ahead / long) * PULSE;
    for (let i = Math.max(Math.floor((middle - 2.2 * PULSE) * width), 0); i < Math.min((middle + 2.2 * PULSE) * width, width); i++) {
      const d = ((i + 0.5) / width - middle) / PULSE;
      const own = hue(cycles * d);
      const along = Math.exp(-2 * d * d);
      for (let j = Math.max(Math.floor(row - 0.16 * height), 0); j < Math.min(row + 0.16 * height, height); j++) {
        const e = ((j + 0.5 - row) / height) / 0.055;
        const w = along * Math.exp(-e * e);
        const q = 4 * (j * width + i);
        for (let k = 0; k < 3; k++) out[q + k] = out[q + k] * (1 - w) + encode(own[k] * (light ? 0.8 : 1)) * w;
      }
    }
  });
}

/** One ion's place and speed, as a cloud for each level of its clock, both squeezed. The fast turning of the trap, common to both, is left out. */
function trapped(c, { frame, theme, keep, box, band, below, small, tiny }) {
  const { t, end, squeeze, lead } = frame;
  const [bx, by, bw, bh] = box;
  const cells = [Math.min(Math.round(bw), 640), Math.min(Math.round(bh), 400)];
  const unit = (0.44 * cells[1]) / 1.5; // cells to the longest cloud's half length
  const [long, thin] = [Math.exp(squeeze), Math.exp(-squeeze)];
  const most = Math.exp(3);
  const size = (0.62 + 0.38 * (long / most)) * 1.5 * unit; // half the length of the cloud drawn
  const [a, b] = [size, Math.max((size * thin) / long, 1.6)];
  const { ground, light } = theme;
  keep.field ??= {};
  pixels(c, {
    width: cells[0], height: cells[1], at: box, keep: keep.field,
    fill: (out) => {
      const clouds = [0, lead].map((turns) => ({ co: Math.cos(TURN * turns), si: Math.sin(TURN * turns), own: hue(turns) }));
      for (let j = 0, q = 0; j < cells[1]; j++) for (let i = 0; i < cells[0]; i++, q += 4) {
        const [u, v] = [i + 0.5 - cells[0] / 2, cells[1] / 2 - j - 0.5];
        let [r, g, bl, cover] = [0, 0, 0, 0];
        clouds.forEach(({ co, si, own }) => {
          const [m, n] = [(u * co + v * si) / a, (v * co - u * si) / b];
          const e = 2 * (m * m + n * n);
          const glow = (light ? 2 : 1) * Math.exp(-e) + (light ? 0.5 : 0.22) * Math.exp(-2 * m * m - Math.abs(n * b) / (0.05 * cells[1]));
          r += glow * own[0];
          g += glow * own[1];
          bl += glow * own[2];
          cover += glow;
        });
        const stays = light ? 1 - Math.min(cover, 1) : 1;
        const gain = light ? 0.85 : 1;
        out[q] = encode(ground[0] * stays + gain * r);
        out[q + 1] = encode(ground[1] * stays + gain * g);
        out[q + 2] = encode(ground[2] * stays + gain * bl);
        out[q + 3] = 255;
      }
    },
  });
  const [mx, my] = [bx + bw / 2, by + bh / 2];
  polyline(c, [[bx, my], [bx + bw, my]], theme.line, 1);
  polyline(c, [[mx, by], [mx, by + bh]], theme.line, 1);
  c.strokeStyle = theme.line;
  c.lineWidth = 1;
  c.strokeRect(...box);
  c.font = `13px ${SANS}`;
  c.textAlign = "left";
  c.fillStyle = theme.ink;
  if (!tiny) c.fillText(NAMES.ion, bx, 20);
  c.fillStyle = theme.soft;
  c.textAlign = "right";
  if (!tiny) c.fillText("place →", bx + bw - 6, my - 6);
  c.save();
  c.translate(mx - 6, by + 6);
  c.rotate(-Math.PI / 2);
  if (!tiny) c.fillText("speed →", 0, 0);
  c.restore();
  // Which cloud is which, at the ends that lie to the right and upwards.
  const scale = bw / cells[0];
  const name = (words, turns, side, drop = 0) => {
    const [ex, ey] = [mx + side * Math.cos(TURN * turns) * a * scale * 0.93, my - side * Math.sin(TURN * turns) * a * scale * 0.93 + drop];
    c.fillStyle = theme.ink;
    c.textAlign = ex > mx + 10 ? "left" : ex < mx - 10 ? "right" : "center";
    c.fillText(words, Math.min(Math.max(ex + (ex > mx + 10 ? 8 : ex < mx - 10 ? -8 : 0), bx + 90), bx + bw - 90), Math.min(Math.max(ey + 4, by + 16), by + bh - 8));
  };
  if (!tiny) name("lower level", 0, -1, 26);
  if (!small) name("upper level", lead, 1);
  beside(c, theme, frame, [bx + bw + (small ? 8 : 20), by, band, bh], keep, small);
  if (below) under(c, theme, frame, [bx, by + bh + 24, bw, below], (s) => bx + s * bw, t / end, small);
}

/** What comes out, if the paths are joined now: brighter where more atoms go one way, against the phase that the lab adds, upwards. */
function beside(c, theme, frame, [x, y, w, h], keep, small) {
  const { overlap: z, scheme, lead } = frame;
  const cells = 220;
  const p = scheme === "three" ? (v) => 1.5 * ofThree(v, lead) - 0.5 : (v) => chance(z, v); // its beat never goes below 1/2
  keep.fringe ??= {};
  pixels(c, {
    width: 1, height: cells, at: [x, y, w, h], keep: keep.fringe,
    fill: (out) => {
      for (let j = 0; j < cells; j++) {
        const glow = 0.03 + 0.92 * Math.max(p((0.5 - (j + 0.5) / cells) * 4), 0);
        for (let k = 0; k < 3; k++) out[4 * j + k] = theme.tone(k, glow);
        out[4 * j + 3] = 255;
      }
    },
  });
  c.strokeStyle = theme.line;
  c.lineWidth = 1;
  c.strokeRect(x, y, w, h);
  c.textAlign = "center";
  c.fillStyle = theme.soft;
  if (h > 90) c.fillText(small ? "Out" : "Comes out", x + w / 2, 20);
}

const TIME = { held: "Seconds held at two heights", twin: "Seconds since they parted", three: "Seconds", photon: "Milliseconds in the fibre", falling: "Seconds since the paths parted", ion: "Seconds in the trap" };
/** How strong the fringe is, over the same time as the painting. */
function under(c, theme, frame, box, x, now, small) {
  const { scheme, curve, contrast, turns, end, start, apex } = frame;
  c.textAlign = "left";
  c.font = `${small ? 11 : 12}px ${SANS}`;
  const scale = scheme === "photon" ? 1000 : 1;
  const bottom = { at: (v) => x(v / end / scale), ticks: even(0, end * scale), name: scheme === "falling" ? "Seconds after the paths part that the clock is started" : TIME[scheme] };
  if (scheme === "falling") {
    // Every start gives its own shift between the fringes of the two levels.
    const most = turns * apex * TURN * 1000; // in thousandths of a radian
    const y = (v) => box[1] + box[3] * (0.5 - (0.44 * v) / most);
    axes(c, theme, box, { bottom, left: { at: y, ticks: [[most, `+${+most.toPrecision(2)}`], [0, "0"], [-most, `−${+most.toPrecision(2)}`]] } });
    polyline(c, [[x(0), y(0)], [x(1), y(0)]], theme.line, 1);
    polyline(c, [[x(0), y(most)], [x(1), y(-most)]], theme.strong, 2);
    disc(c, x(start / end), y(turns * (apex - start) * TURN * 1000), 5, theme.strong, theme.paper, 1.5);
    c.textAlign = "right";
    c.fillStyle = theme.ink;
    if (box[3] > 50) c.fillText("Shift between the two levels' fringes, mrad", box[0] + box[2] - 8, box[1] + 15);
    return;
  }
  const y = (v) => box[1] + (1 - v) * (box[3] - 3) + 1.5;
  axes(c, theme, box, { bottom, left: { at: y, ticks: box[3] > 60 ? [[0, "0"], [0.5, "50%"], [1, "100%"]] : [[0, "0"], [1, "100%"]] } });
  const line = curve.map((v, i) => [x(i / (curve.length - 1)), y(v)]);
  polyline(c, line, theme.rule, 1.5);
  polyline(c, [...line.filter(([v]) => v < x(now)), [x(now), y(contrast)]], theme.strong, 2.5);
  disc(c, x(now), y(contrast), 5, theme.strong, theme.paper, 1.5);
}

export function chart(c, { frame, w, h, theme }) {
  const { overlap: z, each, upper, scheme, lead, total } = frame;
  const y = (v) => h - 4 - v * (h - 10);
  const curve = (f) => Array.from({ length: 181 }, (_, i) => [(i * w) / 180, y(f((i / 180 - 0.5) * 3))]);
  polyline(c, [[0, y(0.5)], [w, y(0.5)]], theme.line, 1);
  if (scheme === "three") {
    polyline(c, curve((x) => ofThree(x, lead)), theme.strong, 2.5);
  } else {
    if (each.length === 1 && upper > 0 && upper < 1 && scheme !== "photon" && scheme !== "ion") {
      const turn = TURN * (scheme === "falling" ? total : lead);
      polyline(c, curve((x) => chance({ re: 1, im: 0 }, x)), theme.soft, 1);
      polyline(c, curve((x) => chance({ re: Math.cos(turn), im: Math.sin(turn) }, x)), theme.soft, 1, [4, 4]);
    }
    polyline(c, curve((x) => chance(z, x)), theme.strong, 2.5);
  }
  polyline(c, [[0, h - 2], [w, h - 2]], theme.rule, 1);
}
