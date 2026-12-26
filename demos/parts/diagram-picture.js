// How a board of feynman-sandbox.js looks: where its lines run, what is under a finger, and the drawing itself, large with loose ends or as small as a stamp.

import { SANS, SERIF, disc, polyline } from "../kit/draw.js";
import { anti, kindOf, nameOf, vertexOf } from "./standard-model.js";
import { laidOut, portAt, solve } from "./feynman-sandbox.js";
import { reactionOf } from "./feynman.js";
import { lineIn, lineOf, tinted, vertexIn } from "./diagram-colours.js";

const { PI, abs, atan2, cos, hypot, max, min, round, sin } = Math;
const TURN = 2 * PI;
const apart = (a, b) => abs(((((a - b) % TURN) + 3 * PI) % TURN) - PI);

// --- lines ----------------------------------------------------------------------------------------------------------------------
/** A line from a to b that bulges to one side by `bend` of its length, as a function of the way along it: [x, y, along x, along y]. */
function course([x0, y0], [x1, y1], bend = 0) {
  const [dx, dy] = [x1 - x0, y1 - y0];
  const [mx, my] = [(x0 + x1) / 2 + 2 * bend * dy, (y0 + y1) / 2 - 2 * bend * dx];
  const at = (u) => {
    const v = 1 - u;
    const [tx, ty] = [2 * v * (mx - x0) + 2 * u * (x1 - mx), 2 * v * (my - y0) + 2 * u * (y1 - my)];
    const l = hypot(tx, ty) || 1;
    return [v * v * x0 + 2 * u * v * mx + u * u * x1, v * v * y0 + 2 * u * v * my + u * u * y1, tx / l, ty / l];
  };
  let long = 0;
  for (let i = 1; i <= 12; i++) long += hypot(at(i / 12)[0] - at((i - 1) / 12)[0], at(i / 12)[1] - at((i - 1) / 12)[1]);
  return { at, long };
}
/** A line that runs smoothly through several points, with all corners rounded. */
export function along(points) {
  if (points.length === 2) return Object.assign(course(...points), { straight: true });
  const dense = [points[0]];
  for (let i = 1; i < points.length; i++) {
    const [p, a, b, q] = [points[i - 2] ?? points[i - 1], points[i - 1], points[i], points[i + 1] ?? points[i]];
    const reach = hypot(b[0] - a[0], b[1] - a[1]) / 3;
    const [ta, tb] = [[p, b], [a, q]].map(([[x0, y0], [x1, y1]]) => [((x1 - x0) * reach) / (hypot(x1 - x0, y1 - y0) || 1), ((y1 - y0) * reach) / (hypot(x1 - x0, y1 - y0) || 1)]);
    for (let k = 1; k <= 24; k++) {
      const [u, v] = [k / 24, 1 - k / 24];
      dense.push([0, 1].map((d) => v ** 3 * a[d] + 3 * v * v * u * (a[d] + ta[d]) + 3 * v * u * u * (b[d] - tb[d]) + u ** 3 * b[d]));
    }
  }
  const far = [0];
  for (let i = 1; i < dense.length; i++) far.push(far[i - 1] + hypot(dense[i][0] - dense[i - 1][0], dense[i][1] - dense[i - 1][1]));
  const long = far.at(-1);
  const at = (u) => {
    const i = max(1, min(dense.length - 1, far.findIndex((v) => v >= u * long)));
    const [a, b] = [dense[i - 1], dense[i]];
    const step = far[i] - far[i - 1] || 1;
    const k = (u * long - far[i - 1]) / step;
    return [a[0] + k * (b[0] - a[0]), a[1] + k * (b[1] - a[1]), (b[0] - a[0]) / step, (b[1] - a[1]) / step];
  };
  return { at, long, steps: 200 };
}
/** What moves as time does: a point on each line where it crosses the upright line at x. */
export function runners(c, ways, x, theme) {
  for (const { at } of ways) {
    for (let i = 0, last = at(0); i < 40; i++) {
      const next = at((i + 1) / 40);
      if ((last[0] - x) * (next[0] - x) <= 0 && abs(next[0] - last[0]) > 0.3) {
        const k = (x - last[0]) / (next[0] - last[0]);
        const y = last[1] + k * (next[1] - last[1]);
        disc(c, x, y, 7, theme.veil(0.18));
        disc(c, x, y, 3.4, theme.strong);
      }
      last = next;
    }
  }
}
const shapes = { quark: "arrow", lepton: "arrow", neutrino: "arrow", photon: "wave", Z: "zigzag", W: "zigzag", gluon: "coil", higgs: "dash", any: "arrow" };

/** One line: `kind` of particle, its course, how large everything is (1 on the board), and how far the waves on it have run, in turns. */
export function strand(c, kind, way, colour, { size = 1, width = 1.7, phase = 0, back = false } = {}) {
  const { at, long, arrowAt = 0.5 } = way;
  const shape = shapes[kind];
  const wide = width * (size < 0.8 ? 0.8 : 1);
  if (shape === "arrow" || shape === "dash") {
    const n = way.straight ? 1 : way.steps ?? 24;
    polyline(c, Array.from({ length: n + 1 }, (_, i) => at(i / n).slice(0, 2)), colour, wide, shape === "dash" ? [5 * size, 4 * size] : []);
    if (shape === "dash" || long < 14 * size) return;
    const [x, y, tx, ty] = at(arrowAt);
    const [l, s] = [min(8 * size, long / 3), back ? -1 : 1];
    const tip = [x + 0.5 * s * l * tx, y + 0.5 * s * l * ty];
    c.beginPath();
    c.moveTo(...tip);
    c.lineTo(tip[0] - s * l * tx - 0.45 * l * ty, tip[1] - s * l * ty + 0.45 * l * tx);
    c.lineTo(tip[0] - s * l * tx + 0.45 * l * ty, tip[1] - s * l * ty - 0.45 * l * tx);
    c.closePath();
    c.fillStyle = colour;
    c.fill();
    return;
  }
  const pitch = (shape === "coil" ? 8.5 : shape === "wave" ? 13 : 10) * size;
  const turns = max(round(long / pitch), 2);
  const r = (shape === "coil" ? 4.4 : 4.2) * size;
  const steps = shape === "zigzag" ? 4 * turns : turns * (size < 0.8 ? 10 : 16);
  polyline(c, Array.from({ length: steps + 1 }, (_, i) => {
    const u = i / steps;
    const [x, y, tx, ty] = at(u);
    const a = TURN * turns * u;
    if (shape === "coil") return [x + r * sin(a) * tx + r * (1 - cos(a)) * ty * 0.9, y + r * sin(a) * ty - r * (1 - cos(a)) * tx * 0.9];
    const side = shape === "wave" ? r * sin(a - TURN * phase) * min(1, 5 * u, 5 * (1 - u)) : i % 4 === 1 ? r : i % 4 === 3 ? -r : 0;
    return [x + side * ty, y - side * tx];
  }), colour, wide);
}

// --- where things are -----------------------------------------------------------------------------------------------------------
const PAD = 34;
/**
 * A board in a rectangle [x, y, w, h]: `at` with the place of each vertex and port, `lines` that are joined, and `ends` that are loose. `size` is 1 on the board and less on
 * a stamp, whose outer lines have no room for names unless `named`.
 */
export function geometry(board, [x, y, w, h], { size = 1, named = true, places = {} } = {}) {
  const pad = named ? PAD * max(size, 0.55) : 5;
  const to = (p) => [x + pad + p.x * (w - 2 * pad), y + p.y * h]; // `places` has [x, y] for ports that do not stand at the sides
  const got = solve(board) ?? {};
  const at = Object.fromEntries([...board.ports.map((p) => [p.id, places[p.id] ? to({ x: places[p.id][0], y: places[p.id][1] }) : to(portAt(board, p.id))]), ...board.vertices.map((v) => [v.id, to(v)])]);
  const port = Object.fromEntries(board.ports.map((p) => [p.id, p]));
  const codeAt = ([id, i]) => (port[id] ? (port[id].out ? port[id].code : anti(port[id].code)) : got[id]?.[i]); // enters there
  const seen = new Map();
  const lines = board.joins.map(([a, b], n) => {
    const pair = [a[0], b[0]].sort().join();
    const k = seen.get(pair) ?? 0;
    seen.set(pair, k + 1);
    const twins = board.joins.filter((j) => [j[0][0], j[1][0]].sort().join() === pair).length;
    const flip = a[0] < b[0] ? 1 : -1;
    const bend = board.bends?.[n] ?? (twins > 1 ? flip * (k - (twins - 1) / 2) * 0.7 : 0);
    const code = codeAt(b) ?? anti(codeAt(a) ?? "A");
    return { n, a, b, code, way: Object.assign(course(at[a[0]], at[b[0]], bend), { straight: !bend, arrowAt: port[a[0]] ? 0.36 : port[b[0]] ? 0.64 : 0.5 }), outer: Boolean(port[a[0]] || port[b[0]]) };
  });
  const used = new Set(board.joins.flat().map(([id, i]) => `${id}:${i}`));
  const ends = [];
  for (const p of board.ports) {
    if (used.has(`${p.id}:0`)) continue;
    const s = p.out ? -1 : 1;
    ends.push({ end: [p.id, 0], from: at[p.id], tip: [at[p.id][0] + s * 40 * size, at[p.id][1]], code: anti(codeAt([p.id, 0])), port: p });
  }
  const long = 40 * size;
  for (const v of board.vertices) {
    const legs = vertexOf(v.kind).legs;
    const free = legs.map((_, i) => i).filter((i) => !used.has(`${v.id}:${i}`));
    if (!free.length) continue;
    const taken = lines.flatMap((l) => (l.a[0] === v.id ? [l.way.at(0)] : []).concat(l.b[0] === v.id ? [l.way.at(1).map((q, i) => (i > 1 ? -q : q))] : [])).map(([, , tx, ty]) => atan2(ty, tx));
    const angles = spread(free.map((i) => wish(board, v, legs, i, at, ends)), taken);
    free.forEach((i, k) => {
      const a = angles[k];
      ends.push({ end: [v.id, i], from: at[v.id], tip: [at[v.id][0] + long * cos(a), at[v.id][1] + long * sin(a)], code: codeAt([v.id, i]) ?? null, leg: legs[i], left: cos(a) < -0.05 });
    });
  }
  return { board, at, lines, ends, size, got };
}
/** Where a loose line would like to point: at an outer line that it fits, or else in from the left and out to the right. */
function wish(board, v, legs, i, at, ends) {
  const leg = legs[i];
  const fits = ends.filter((e) => e.port && (leg === "in" || leg === "out" ? kindOf(e.code).spin === 1 / 2 && e.code.endsWith("~") === (leg === "out") : e.code === leg || (leg === "W" && e.code.startsWith("W"))));
  if (fits.length) {
    const [x, y] = at[v.id];
    const [near] = fits.map((e) => [e.tip[0] - x, e.tip[1] - y]).sort((p, q) => hypot(...p) - hypot(...q));
    return atan2(near[1], near[0]);
  }
  const first = v.x < 0.5;
  if (leg === "in") return first ? -0.78 * PI : 0.22 * PI;
  if (leg === "out") return first ? 0.78 * PI : -0.22 * PI;
  if (legs.length === 3 && (legs[0] === "in" || i === 2)) return first ? 0 : PI;
  return (legs.length === 3 ? [-0.78 * PI, 0.78 * PI][i] : [-0.75, 0.75, 0.25, -0.25][i] * PI) + (first || legs.length > 3 ? 0 : PI);
}
/** Directions near those wished for, and far enough from each other and from those that are taken. */
function spread(wishes, taken) {
  const now = [...wishes];
  for (let round = 0; round < 3; round++) {
    wishes.forEach((want, i) => {
      let best = Infinity;
      let choice = now[i];
      for (let k = 0; k < 24; k++) {
        const a = want + (k * TURN) / 24;
        let cost = 1.2 * (1 - cos(a - want));
        for (const other of [...taken, ...now.filter((_, j) => j !== i)]) cost += (0.75 / max(apart(a, other), 0.02)) ** 3;
        if (cost < best - 1e-9) [best, choice] = [cost, a];
      }
      now[i] = choice;
    });
  }
  return now;
}

/** What is at a point: a vertex, a loose end or a joined line, whichever is nearest, or null. `reach` is wider for a finger. */
export function under(geo, x, y, reach = 16) {
  let best = null;
  const take = (d, it) => {
    if (d < (best?.d ?? 1)) best = { ...it, d };
  };
  for (const v of geo.board.vertices) take(hypot(geo.at[v.id][0] - x, geo.at[v.id][1] - y) / (reach + 2), { vertex: v.id });
  for (const e of geo.ends) take(hypot(e.tip[0] - x, e.tip[1] - y) / reach, { end: e.end });
  if (best) return best;
  for (const l of geo.lines) for (let i = 1; i < 16; i++) {
    const [px, py] = l.way.at(i / 16);
    take(hypot(px - x, py - y) / (0.8 * reach), { line: l.n });
  }
  return best;
}

// --- drawing --------------------------------------------------------------------------------------------------------------------
/**
 * Words in the middle of a point. A name's `_` lowers what follows, and `~` in front puts a bar over the first letter, because not every font has the signs for either.
 */
function lettered(c, text, x, y, { size = 15, colour, align = "center" }) {
  const bar = text.startsWith("~");
  const [main, low = ""] = text.slice(bar ? 1 : 0).split("_");
  const small = 0.68 * size;
  const font = (s) => (c.font = `italic ${s}px ${SERIF}`);
  font(size);
  const wide = measured(c, main, size);
  font(small);
  const lower = low ? measured(c, low, small) : 0;
  const from = align === "left" ? x : align === "right" ? x - wide - lower : x - (wide + lower) / 2;
  c.fillStyle = colour;
  c.textAlign = "left";
  c.textBaseline = "middle";
  if (low) c.fillText(low, from + wide, y + 0.32 * size);
  font(size);
  c.fillText(main, from, y);
  c.textBaseline = "alphabetic";
  if (bar) polyline(c, [[from + 0.12 * size, y - 0.42 * size], [from + wide + 0.05 * size, y - 0.42 * size]], colour, max(0.07 * size, 1));
}
const WIDTHS = { " ./i,jlft·:;": 0.28, "()[]²³⁴₃srz": 0.36, "⁺⁻ceνγvxyk": 0.43, "Wm": 0.8, "−+QGHDψ½¼": 0.7, "μFAPVTLZΓ": 0.59, "…M": 0.9 };
const widthOf = (ch) => +(Object.entries(WIDTHS).find(([these]) => these.includes(ch))?.[1] ?? 0.5);
/** How wide a word is. A still cannot measure, and there every letter seems equally wide, so the usual widths of a serif font take over. */
const measured = (c, word, size) => (c.measureText("i").width === c.measureText("W").width ? size * [...word.normalize("NFC").replace(/\u0304/g, "")].reduce((s, ch) => s + widthOf(ch), 0) : c.measureText(word).width);
/**
 * A formula on one line: letters in italics, `^` and `_` raise and lower the letters that follow, and `cos`, `sin`, `Tr` and `with` stand upright. It is made smaller if it is wider than
 * `most`. Returns its width. `quiet` only measures.
 */
export function formula(c, text, x, y, { size = 16, colour, align = "center", most = Infinity, quiet = false } = {}) {
  const parts = text.match(/[_^][\p{L}\d′]+|cos|sin|Tr|with|h\.c\.|GeV|\p{L}\u0304?|\s+|[^\p{L}\s_^]+/gu);
  const set = (s, draw) => {
    let at = align === "center" ? x - draw / 2 : x;
    let last = [0, 0, ""]; // where an upper or a lower index began and ended, so that the other can stand over it
    for (const part of parts) {
      const kind = part[0];
      const low = kind === "_" || kind === "^";
      const word = low ? part.slice(1) : part;
      c.font = `${/^\p{L}/u.test(word) && !/^(cos|sin|Tr|with|h\.c\.|GeV)$/.test(word) ? "italic " : ""}${low ? 0.68 * s : s}px ${SERIF}`;
      const wide = measured(c, word, low ? 0.68 * s : s);
      const from = low && last[2] && last[2] !== kind ? last[0] : at;
      if (draw !== null && word.trim()) c.fillText(word, from, y + (kind === "_" ? 0.24 * s : kind === "^" ? -0.36 * s : 0));
      last = low ? [from, 0, last[2] && last[2] !== kind ? "" : kind] : [0, 0, ""];
      at = low ? max(at, from + wide + 0.04 * s) : at + wide + (/\p{L}/u.test(word) ? 0.04 * s : 0);
    }
    return at - (align === "center" ? x - draw / 2 : x);
  };
  c.fillStyle = colour;
  c.textAlign = "left";
  const wide = set(size, null);
  const s = min(size, (size * most) / wide);
  if (!quiet) set(s, (wide * s) / size);
  return (wide * s) / size;
}
/** A line's name for `lettered`. */
export const letters = (code) => {
  const p = kindOf(code);
  if (p.kind === "neutrino") return `${code.endsWith("~") ? "~" : ""}ν_${{ ve: "e", vm: "μ", vt: "τ" }[p.id]}`;
  return p.kind === "quark" && code.endsWith("~") ? `~${p.id}` : nameOf(code);
};
const short = (code) => (code.startsWith("W") ? "W" : kindOf(code).kind === "lepton" ? kindOf(code).name : letters(kindOf(code).id));
const isPlain = (code) => !code.endsWith("~");

/**
 * Draws a board. `colour` is that of its lines, `phase` runs the waves on. `loose: false` leaves out loose ends and `names: false` all names. The last `offered` joins are
 * drawn as not made yet. `sides` says of the loose lines of a board without ports which come in. A theme from `tinted` colours what is drawn in `ink` or `strong`; names stay as they are.
 */
export function drawBoard(c, geo, theme, { colour = theme.ink, phase = 0, names = true, loose = true, offered = 0, inner = true, sides = null } = {}) {
  const { size } = geo;
  const first = geo.lines.length - offered;
  for (const l of geo.lines) {
    const kind = kindOf(l.code).kind;
    // An arrow runs from a to b if what enters b is matter.
    strand(c, kind, l.way, l.n >= first ? theme.soft : lineIn(theme, colour, l.code), { size, phase: phase, back: !isPlain(l.code), width: l.n >= first ? 1.3 : 1.7 });
    if (names && inner && !l.outer) {
      const [x, y, tx, ty] = l.way.at(0.5);
      const off = (kind === "gluon" ? 19 : 16) * max(size, 0.72);
      // The name goes above a level line and to the right of an upright one.
      const [nx, ny] = ty * ty > 0.3 ? (ty > 0 ? [ty, -tx] : [-ty, tx]) : tx > 0 ? [ty, -tx] : [-ty, tx];
      lettered(c, short(l.code), x + off * nx, y + off * ny, { size: 15 * max(size, 0.8), colour });
    }
  }
  if (loose) {
    for (const e of geo.ends) {
      const kind = e.code ? kindOf(e.code).kind : e.leg === "in" || e.leg === "out" ? "any" : e.leg === "W" ? "W" : kindOf(e.leg).kind;
      const into = e.port ? isPlain(e.code) : !(e.leg === "in" || (e.code && isPlain(e.code) && e.leg !== "out"));
      strand(c, kind, Object.assign(course(e.from, e.tip), { straight: true }), e.port ? lineIn(theme, colour, e.code) : theme.soft, { size, phase, back: !into });
      disc(c, ...e.tip, 4.5 * size, theme.paper, theme.soft, 1.5);
    }
  }
  if (names) {
    for (const p of geo.board.ports) {
      const [x, y] = geo.at[p.id];
      lettered(c, letters(p.code), x + (p.out ? 1 : -1) * 6 * max(size, 0.6), y, { size: 16 * max(size, 0.75), colour, align: p.out ? "left" : "right" });
    }
    if (loose && !geo.board.ports.length) {
      for (const e of geo.ends) {
        if (!e.code) continue;
        const [dx, dy] = [e.tip[0] - e.from[0], e.tip[1] - e.from[1]];
        const l = hypot(dx, dy) || 1;
        lettered(c, letters(sides?.[e.end.join(":")] === "in" ? e.code : anti(e.code)), e.tip[0] + (15 * dx) / l, e.tip[1] + (15 * dy) / l, { size: 16, colour });
      }
    }
  }
  for (const v of geo.board.vertices) disc(c, ...geo.at[v.id], (size < 0.8 ? 2.4 : 4.5), vertexIn(theme, colour, v.kind));
}

let sample = null;
/** A colour scheme on a diagram as small as a stamp, in which each scheme has something to tell apart: an electron and an antineutrino become a b, an anti-c and a gluon. */
export function swatch(c, w, h, scheme, theme) {
  sample ??= laidOut(reactionOf(["e", "ve~"], ["b", "g", "c~"]), 0);
  drawBoard(c, geometry(sample, [0, 1, w, h - 2], { size: 0.5, named: false }), tinted(theme, scheme), { names: false });
}
/** What each kind of line stands for, in a box w wide and h high. */
export function drawKey(c, w, h, theme) {
  const rows = [["quark", "matter, with its arrow", "u", "d", "e", "ve"], ["photon", "photon", "A"], ["W", "W and Z", "W+", "Z"], ["gluon", "gluon", "g"], ["higgs", "Higgs", "H"]];
  c.font = `12px ${SANS}`;
  c.textAlign = "left";
  rows.forEach(([kind, name, ...codes], i) => {
    const y = ((i + 0.6) * h) / rows.length;
    strand(c, kind, Object.assign(course([12, y], [72, y]), { straight: true }), lineOf(theme, theme.ink, codes), { size: 0.9 });
    c.fillStyle = theme.soft;
    c.fillText(name, 86, y + 4);
  });
}
/** A vertex by itself, with its lines all round and, if `line` is given, their particles. `codes` are those particles where there is no room to name them. */
export function drawVertex(c, id, [x, y], long, theme, { line = null, codes: given = line, size = 1, colour = theme.ink, phase = 0 } = {}) {
  const { legs, lines } = vertexOf(id);
  const n = legs.length;
  const codes = given ?? lines[0];
  legs.forEach((leg, i) => {
    const a = n === 4 ? [-0.75, 0.75, -0.25, 0.25][i] * PI : leg === "in" ? -0.75 * PI : leg === "out" ? 0.75 * PI : legs[0] === "in" || i === 2 ? 0 : [-0.72, 0.72][i] * PI;
    const tip = [x + long * cos(a), y + long * sin(a)];
    const kind = kindOf(codes[i]).kind;
    strand(c, kind, Object.assign(course(tip, [x, y]), { straight: true }), lineOf(theme, colour, (given ? [given] : lines).map((l) => l[i])), { size, phase, back: leg === "out" });
    if (line) lettered(c, letters(leg === "out" ? anti(codes[i]) : codes[i]), x + (long + 14) * cos(a), y + (long + 14) * sin(a), { size: 17, colour });
  });
  disc(c, x, y, size < 0.8 ? 2.2 : 4.5, vertexIn(theme, colour, id));
}
export { lettered };
/** Which loose lines of a free board come in: those that point left. */
export const sidesOf = (geo) => Object.fromEntries(geo.ends.filter((e) => !e.port).map((e) => [e.end.join(":"), e.left ? "in" : "out"]));
