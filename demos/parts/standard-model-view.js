// The pictures of the Standard Model lab, and what a hand can do on them. What they show is worked out in demos/standard-model.js.

import { css, phaseColour } from "../kit/colour.js";
import { axes, decades, even, legend, power, ratios } from "../kit/axes.js";
import { SANS, disc, polyline } from "../kit/draw.js";
import { FERMIONS, PARTICLES, VERTICES, charges, kindOf, vertexOf } from "./standard-model.js";
import { moved, reachOut } from "./feynman-sandbox.js";
import { ALL, dock, levelOf } from "./diagram-levels.js";
import { drawBoard, drawVertex, formula, geometry, lettered, letters, runners, sidesOf, strand, under } from "./diagram-picture.js";
import { called, numberLines, valueOf } from "./diagram-numbers.js";
import { termsOf } from "./diagram-equation.js";
import { termsOn, termsWith } from "./lagrangian.js";
import { alike, drawSheet, equationFor, sheetPlace } from "./equation-sheet.js";
import { calling, chosenHand, exists } from "./handedness.js";
import { drawHues, keyHigh, lineIn, tinted } from "./diagram-colours.js";

const { PI, abs, ceil, floor, hypot, log10, max, min } = Math;
const clamp = (v) => min(max(v, 0), 1);
const ease = (v) => clamp(v) ** 2 * (3 - 2 * clamp(v));
export const inside = (p, [x, y, w, h]) => p.x >= x && p.x <= x + w && p.y >= y && p.y <= y + h;
export const words = (c, text, x, y, colour, { size = 12, align = "left", bold = false } = {}) => {
  c.font = `${bold ? "600 " : ""}${size}px ${SANS}`;
  c.fillStyle = colour;
  c.textAlign = align;
  c.fillText(text, x, y);
  c.textAlign = "left";
};
/** Words on several lines, no wider than `wide`. Returns where the next line would be. */
function lines(c, text, x, y, wide, colour, { size = 12, most = 9, lead = 1.4 } = {}) {
  c.font = `${size}px ${SANS}`;
  let row = "";
  let n = 0;
  const put = () => {
    if (n < most) words(c, row, x, y + n * size * lead, colour, { size });
    n++;
  };
  for (const word of text.split(" ")) {
    const next = row ? `${row} ${word}` : word;
    if (row && c.measureText(next).width > wide) {
      put();
      row = word;
    } else row = next;
  }
  if (row) put();
  return y + n * size * lead;
}
/** How much height the key of the colours takes. Where that would leave too little for the picture, there is none. */
export const keyOf = ({ w, h, head, room: low, params }) => {
  const high = keyHigh(params?.colours, w);
  return h - (head || 0) - (low || 0) - 20 - high < 160 ? 0 : high;
};
/** The part of the stage that no button covers, and that the key of the colours leaves. `key` is how high that is, where it is not as wide as the picture. */
export const room = ({ w, h, head = 0, room: low = 0, params, key = keyOf({ w, h, head, room: low, params }) }) => [0, (head || 0) + 10, w, h - (head || 0) - (low || 0) - 20 - key];
/** What all pictures on the stage have in common: the colours that are picked, with their key at the bottom. The mirror has none, since a colour there would say nothing. */
export const coloured = (picture) => (c, given) => {
  const state = given.params.view === "mirror" ? { ...given, params: { ...given.params, colours: "plain" } } : given;
  const theme = tinted(state.theme, state.params.colours);
  picture(c, { ...state, theme });
  if (!theme.hue || !keyOf(state)) return;
  const [x, y, w, h] = room(state);
  drawHues(c, [x, y + h + 6, w], theme);
};

// --- the sandbox ----------------------------------------------------------------------------------------------------------------
/** Where things stand in the sandbox: the diagrams found along the top, the board, and the tray of vertices along the bottom. */
export function sandboxPlaces(state) {
  const [x, y, w, h] = room(state);
  const { slots, parts, level, book } = state.frame;
  const small = h < 280; // on a slide
  const tight = Boolean(state.frame.equation) && !small && h < 440 && w < 820; // a small phone, where the equation needs a part of the height too
  const kinds = parts ?? VERTICES.map((v) => v.id);
  const across = min(kinds.length, small ? 19 : w >= 430 ? 10 : 7);
  const rows = ceil(kinds.length / across);
  const cell = [min((w - 16) / across, 110), small ? 24 : tight ? 36 : min(w >= 830 ? 58 : 48, max(34, (0.34 * h) / rows))];
  const tray = [x + (w - across * cell[0]) / 2, y + h - rows * cell[1], across * cell[0], rows * cell[1]];
  const shelf = (slots || level) && !small ? min(tight ? (book ? 50 : 36) : 64, 0.17 * h) : 0;
  // In a level the diagrams stand under its name, and leave room for the way to the others.
  const top = book && shelf ? 24 : 0;
  const wide = slots ? min((w - 16 - (book && w >= MAP ? 52 * CHAPTER + 12 : 0)) / slots, 1.55 * (shelf - top) + 8) : 0;
  const board = [x + 8, y + (shelf ? shelf + 8 : 0), w - 16, h - (shelf ? shelf + 8 : 0) - tray[3] - (small ? 6 : 14)];
  // The equation stands beside the board, or in a strip under it, over the whole of it while the Lagrangian is open there.
  const sheet = state.frame.equation ? sheetPlace([x, y, w, h], tray[3]) : null;
  const paper = !sheet ? null : sheet.beside ? [board[0] + board[2] - sheet.wide, board[1], sheet.wide, board[3]] : [board[0], board[1] + board[3] - sheet.high, board[2], sheet.high];
  if (sheet?.beside) board[2] -= sheet.wide + 8;
  else if (sheet) board[3] -= sheet.high + 6;
  const foot = level ? (small ? 28 : 46) : 0; // for the score of a level
  return { kinds, across, rows, cell, tray, shelf: [x + (book ? 5 : (w - slots * wide) / 2), y + top, slots * wide, shelf - top], wide, board, paper, beside: Boolean(sheet?.beside), field: [board[0], board[1] + 10, board[2], board[3] - 20 - foot] };
}
const cellAt = (p, { kinds, tray, cell, across }) => {
  if (!inside(p, tray)) return null;
  const i = floor((p.y - tray[1]) / cell[1]) * across + min(floor((p.x - tray[0]) / cell[0]), across - 1);
  return kinds[i] ?? null;
};
/** A point of the picture as a place on the board. */
const placeOn = (p, [x, y, w, h]) => ({ x: clamp((p.x - x - 34) / (w - 68)), y: clamp((p.y - y) / h) });

function sandbox(c, state) {
  const { frame, theme, t, keep, hands, still } = state;
  const it = sandboxPlaces(state);
  const phase = still ? 0.2 : t * 0.7;
  if ((frame.level || frame.book) && it.shelf[3]) heading(c, state, it);
  if (frame.slots && !frame.book && it.shelf[3] && it.shelf[0] > 200) { // what is looked for, where there is room beside the stamps
    words(c, frame.title, 10, it.shelf[1] + 0.42 * it.shelf[3], theme.ink, { size: 19 });
    const n = frame.found.length + frame.given.length;
    words(c, n < frame.slots ? `${n} of ${frame.slots} found` : frame.slots === 1 ? "found" : `all ${frame.slots} found`, 10, it.shelf[1] + 0.42 * it.shelf[3] + 20, theme.soft, { size: 13 });
  }
  // The diagrams of this reaction, found or still to find
  for (let i = 0; i < frame.slots && it.shelf[3]; i++) {
    const [x, y, , h] = it.shelf;
    const box = [x + i * it.wide + 3, y, it.wide - 6, h];
    const has = frame.found.includes(i) || frame.given.includes(i);
    const fresh = frame.done?.index === i;
    c.strokeStyle = fresh ? theme.strong : has ? theme.rule : theme.line;
    c.lineWidth = fresh ? 1.8 : 1;
    c.strokeRect(...box);
    if (has) drawBoard(c, geometry(frame.stamps[i], [box[0] + 2, box[1] + 3, box[2] - 4, box[3] - 6], { size: 0.5, named: false }), theme, { names: false, colour: frame.found.includes(i) ? theme.ink : theme.rule });
    else words(c, "?", box[0] + box[2] / 2, box[1] + box[3] / 2 + 6, theme.rule, { size: 16, align: "center" });
  }
  // The board
  const [bx, by, bw, bh] = it.board;
  c.strokeStyle = theme.line;
  c.lineWidth = 1;
  c.strokeRect(bx, by, bw, bh);
  if (frame.state !== "made" && bh > 150) words(c, "time →", bx + bw / 2, by + bh - 7, theme.rule, { size: 11, align: "center" });
  const hold = hands ? keep.hold : null;
  let board = frame.shown ?? frame.board;
  let offered = 0;
  if (hold?.offer) {
    board = hold.offer.board;
    offered = hold.offer.joined;
  }
  const geo = geometry(board, it.field);
  const glow = frame.done ? ease(min((t - frame.done.at) / 0.25, 1)) : 0;
  const equation = it.paper ? equationFor(board, hold?.offer ? sidesOf(geo) : frame.sides ?? (board.ports.length ? null : sidesOf(geo))) : null;
  const lit = alike(it.paper && !hold ? keep.over ?? keep.pick : null, geo);
  drawBoard(c, geo, theme, { phase, offered, sides: hold?.offer ? sidesOf(geo) : frame.sides, colour: glow > 0.5 ? theme.strong : theme.ink });
  if (it.paper) labels(c, geo, equation, lit, theme, { phase, quiet: bw < 300 || bh < 100 });
  // Once a diagram is whole, what goes in runs through it, and again after a rest.
  if ((frame.state === "made" || frame.done || frame.is?.complete) && !hold && !still) runners(c, geo.lines.map((l) => l.way), bx + bw * (((t - (frame.done?.at ?? 0)) % 3.2) / 1.6), theme);
  if (glow) for (const v of board.vertices) disc(c, ...geo.at[v.id], 4.5 + 9 * glow, null, theme.veil(0.8 * (1 - glow) + 0.15), 2);
  if (hold?.end) {
    const from = geo.ends.find((e) => e.end.join() === hold.end.join());
    if (from ?? geo.at[hold.end[0]]) polyline(c, [from?.tip ?? geo.at[hold.end[0]], [hold.x, hold.y]], theme.strong, 1.5, [4, 4]);
    disc(c, hold.x, hold.y, 6, null, theme.strong, 1.5);
  }
  if (!board.vertices.length && !hold) {
    const [mx, my] = [bx + bw / 2, it.field[1] + it.field[3] / 2];
    const rows = frame.slots || frame.level ? ["Drag a vertex up here,", "to where the lines should meet"] : ["Drag vertices up here", "and join their ends"];
    (bw < 560 ? rows : [rows.join(" ")]).forEach((s, i, all) => words(c, s, mx, my + 20 * (i - (all.length - 1) / 2), theme.soft, { size: 14, align: "center" }));
  }
  if (frame.level && frame.state === "made") score(c, state, it);
  else if (frame.level && !frame.shown) { // what is to come out, where it will
    const [x, y] = [bx + bw - 26, it.field[1] + it.field[3] / 2];
    words(c, "make", x, y - 16, theme.soft, { size: 11, align: "center" });
    lettered(c, letters(frame.target), x, y + 2, { size: 19, colour: theme.soft });
    if (frame.twice) lettered(c, letters(frame.target), x, y + 24, { size: 19, colour: theme.soft });
  }
  if (frame.note && !(frame.done && !frame.level)) {
    c.fillStyle = theme.sheer(0.75);
    lines(c, frame.note, bx + 12, by + 18, bw - 24, theme.strong, { size: 13, most: 3 });
  }
  if (frame.fly && !still) { // a vertex that goes back to where it came from
    const u = ease((t - frame.fly.at) / 0.4);
    const cell = trayCell(frame.fly.kind, it);
    if (u < 1) drawVertex(c, frame.fly.kind, [bx + 34 + frame.fly.x * (bw - 68) + u * (cell[0] + it.cell[0] / 2 - bx - 34 - frame.fly.x * (bw - 68)), by + frame.fly.y * bh + u * (cell[1] + it.cell[1] / 2 - by - frame.fly.y * bh)], 34 - 16 * u, theme, { size: 0.8, colour: theme.soft });
  }
  if (it.paper) {
    const numbers = numbersFor(frame);
    const page = keep.page === "numbers" && !numbers ? "equation" : keep.page ?? "equation";
    const whole = !it.beside && page !== "equation" && !hold;
    const box = whole ? [bx, by, bw, it.paper[1] + it.paper[3] - by] : it.paper;
    c.fillStyle = theme.paper;
    c.fillRect(...box);
    c.strokeStyle = theme.line;
    c.lineWidth = 1;
    c.strokeRect(...box);
    const now = termsOf(board);
    keep.sheet = drawSheet(c, box, theme, { equation, lit, terms: frame.used.terms, matter: [...new Set([...now.matter, ...frame.used.matter])], now: now.terms, beside: it.beside, page: whole ? page : "equation", geo, value: frame.here === null || frame.here === undefined || hold ? null : `${called(frame.here, frame.numbers.list.length)} = ${valueOf(frame.numbers, frame.here)}`, numbers });
    keep.covered = whole;
  } else Object.assign(keep, { sheet: null, covered: false });
  // The tray
  it.kinds.map(vertexOf).forEach((v) => {
    const [x, y] = trayCell(v.id, it);
    const on = hold?.kind === v.id || lit.terms.has(v.id);
    c.strokeStyle = on ? theme.strong : theme.line;
    c.lineWidth = 1;
    c.strokeRect(x + 1.5, y + 1.5, it.cell[0] - 3, it.cell[1] - 3);
    const long = min(0.34 * it.cell[0], 0.36 * it.cell[1] - 1);
    const high = it.cell[1] > 40;
    const roomy = it.cell[1] > 52;
    drawVertex(c, v.id, [x + it.cell[0] / 2, y + it.cell[1] / 2 - (roomy ? 7 : high ? 5 : 0)], high ? long * 0.92 : long, theme, { size: roomy ? 0.5 : 0.42, colour: on ? theme.strong : theme.ink });
    if (high) words(c, v.name, x + it.cell[0] / 2, y + it.cell[1] - (roomy ? 7 : 6), theme.soft, { size: roomy ? 11 : 9.5, align: "center" });
  });
}
/** The amplitudes to write beside the board: of a reaction those that are found, and of a board without one all. */
const numbersFor = ({ numbers, slots, mine, found, given, of, book }) => (numbers && numbers.list.length <= 8 && !(book && !found.length && !given.length) ? numberLines(numbers, numbers.list.map((_, i) => !slots || !mine || found.includes(i) || given.includes(i)), of) : null);
/** On the board: the momentum of each line, as the equation names it, and what is lit. */
function labels(c, geo, equation, lit, theme, { phase, quiet }) {
  for (const l of geo.lines) if (lit.lines.has(l.n)) strand(c, kindOf(l.code).kind, l.way, lineIn(theme, theme.strong, l.code), { phase, back: l.code.endsWith("~"), width: 4 });
  for (const v of lit.vertices) disc(c, ...geo.at[v], 11, null, theme.strong, 2);
  if (!equation || quiet) return;
  const name = (s, [x, y, tx, ty], off, on) => {
    // On the other side of the line from the particle's own name
    const [nx, ny] = ty * ty > 0.3 ? (ty > 0 ? [-ty, tx] : [ty, -tx]) : tx > 0 ? [-ty, tx] : [ty, -tx];
    formula(c, s, x + off * nx, y + off * ny + 4, { size: 13, colour: on ? theme.strong : theme.soft });
  };
  for (const l of geo.lines) if (equation.momenta.lines[l.n]) name(equation.momenta.lines[l.n], l.way.at(l.outer ? 0.55 : 0.5), 17, lit.lines.has(l.n));
  for (const e of geo.ends) {
    const s = equation.momenta.ends[e.end.join(":")];
    const [dx, dy] = [e.tip[0] - e.from[0], e.tip[1] - e.from[1]];
    if (s) name(s, [(e.from[0] + e.tip[0]) / 2, (e.from[1] + e.tip[1]) / 2, dx / (hypot(dx, dy) || 1), dy / (hypot(dx, dy) || 1)], 15, lit.ends.has(e.end.join(":")));
  }
}
/** What stands at a point of the sheet: a piece of the equation, a term, a page, or null. */
const onSheet = (p, keep) => [...(keep.sheet ?? [])].reverse().find(([box]) => inside(p, box))?.[1] ?? null;
/** A star of five points about a middle. */
function star(c, x, y, r, theme, on) {
  c.beginPath();
  for (let i = 0; i < 10; i++) {
    const [a, l] = [(i * PI) / 5 - PI / 2, i % 2 ? 0.45 * r : r];
    c[i ? "lineTo" : "moveTo"](x + l * Math.cos(a), y + l * Math.sin(a));
  }
  c.closePath();
  if (on) {
    c.fillStyle = theme.strong;
    c.fill();
  }
  c.strokeStyle = on ? theme.strong : theme.rule;
  c.lineWidth = 1.1;
  c.stroke();
}
/** Where the choices of what to collide stand in a level. */
export function beamPlaces(state) {
  const { shelf: [, y, , high] } = sandboxPlaces(state);
  const { beams } = state.frame;
  if (!high || !beams) return [];
  const [x, , w] = room(state);
  const each = min((w - 16 - (w >= MAP ? 52 * CHAPTER + 20 : 0)) / beams.length, 104);
  return beams.map((_, i) => [x + 8 + i * each, y + 24, each - 6, high - 24]);
}
/** From how wide a picture on all levels stand beside each other, to go from one to another. */
const MAP = 830;
/** They come in chapters of so many, and those of one show at a time. */
const CHAPTER = 10;
export function mapPlaces(state) {
  const { shelf: [, , , high] } = sandboxPlaces(state);
  const [x, y, w] = room(state);
  const { level, book } = state.frame;
  if (!(level ?? book) || !high || w < MAP) return [];
  const from = CHAPTER * floor(((level ?? book).index - 1) / CHAPTER);
  return ALL.slice(from, from + CHAPTER).map((l, i, { length }) => [l.id, [x + w - 8 - 52 * (length - i) + 4, y + 24, 48, high - (book ? 0 : 24)]]);
}
/** Above the board of a level: its name, its stars, and what may go in. */
function heading(c, state) {
  const { frame, theme, w } = state;
  const [, y] = room(state);
  const level = frame.level ?? frame.book;
  words(c, `${level.index}. ${level.name}${frame.book && w >= 560 ? `, ${frame.title}` : ""}`, 9, y + 12, theme.ink, { size: 14, bold: true });
  const best = max(frame.stars, frame.won?.stars ?? 0);
  const all = mapPlaces(state);
  if (!all.length) for (let i = 0; i < 3; i++) star(c, w - 60 + i * 21, y + 8, 8, theme, i < best);
  else words(c, `${ALL.reduce((n, l) => n + (l.id === level.id ? best : frame.all[l.id]?.stars ?? 0), 0)} of ${3 * ALL.length} stars`, w - 9, y + 12, theme.soft, { size: 12, align: "right" });
  all.forEach(([id, [a, b, wide, high]]) => {
    const on = id === level.id;
    const got = on ? best : frame.all[id]?.stars ?? 0;
    c.strokeStyle = on ? theme.strong : theme.line;
    c.lineWidth = on ? 1.8 : 1;
    c.strokeRect(a, b, wide, high);
    words(c, String(ALL.findIndex((l) => l.id === id) + 1), a + wide / 2, b + high / 2 + 1, on ? theme.strong : got ? theme.ink : theme.soft, { size: 14, align: "center", bold: on });
    for (let k = 0; k < 3; k++) star(c, a + wide / 2 + 12 * (k - 1), b + high - 9, 4.2, theme, k < got);
  });
  beamPlaces(state).forEach(([a, b, wide, high], i) => {
    const on = i === frame.beam;
    c.strokeStyle = on ? theme.strong : theme.line;
    c.lineWidth = on ? 1.8 : 1;
    c.strokeRect(a, b, wide, high);
    const names = frame.beams[i];
    names.forEach((code, k) => lettered(c, letters(code), a + wide / 2 + (k - (names.length - 1) / 2) * 32, b + high / 2 + 1, { size: 17, colour: on ? theme.strong : theme.soft }));
  });
}
/** The small picture of a level: the rates seen so far, against the energy or, for what falls apart, one bar each. The dashed lines are where the stars are. */
export function climb(c, { frame, params, w, h, theme, level, text }) {
  const best = level.best[3];
  const { trace, name, state } = frame;
  if (!level.span) {
    const rows = trace.map(([n, seen]) => [n, seen[0][1]]).sort((a, b) => b[1] - a[1]).slice(0, 5);
    if (!rows.length) return words(c, "What you try is kept here.", w / 2, h / 2, theme.soft, { align: "center" });
    const each = min((h - 8) / rows.length, 30);
    rows.forEach(([n, v], i) => {
      const y = 4 + i * each;
      const on = n === name && state === "made";
      words(c, n, 10, y + 12, on ? theme.strong : theme.soft, { size: 11 });
      words(c, text(v), w - 10, y + 12, on ? theme.strong : theme.soft, { size: 11, align: "right" });
      c.fillStyle = on ? theme.strong : theme.bar;
      c.fillRect(10, y + 17, max((w - 20) * (1 + log10(max(v / best, 1e-19)) / 19), 2), 4);
    });
    return undefined;
  }
  const [from, to] = level.span;
  const low = level.id === "needle" ? 0.5 : 1e-4;
  const X = (E) => 10 + (log10(E / from) / log10(to / from)) * (w - 20);
  const Y = (v) => min(h - 16 - (log10(max(v / best, 1e-30) / low) / log10(1.5 / low)) * (h - 22), h - 16);
  polyline(c, [[10, h - 16], [w - 10, h - 16]], theme.rule, 1);
  frame.steps.forEach((s, i) => {
    if (s < low) return;
    polyline(c, [[10, Y(s * best)], [w - 10 - 13 * (i + 2), Y(s * best)]], theme.line, 1, [3, 4]);
    for (let k = 0; k < i + 2; k++) star(c, w - 14 - 12 * k, Y(s * best), 4.5, theme, state === "made" && frame.stars >= i + 2);
  });
  for (const [n, seen] of trace) {
    const now = n === name && state === "made";
    const points = seen.filter(([, v]) => v / best > 0.3 * low).map(([E, v]) => [X(E), Y(v)]);
    if (points.length > 1) polyline(c, points, now ? theme.strong : theme.bar, now ? 2 : 1.2);
    else if (points.length) disc(c, ...points[0], 2, now ? theme.strong : theme.bar);
  }
  const E = min(max(params.tune, from), to);
  polyline(c, [[X(E), 4], [X(E), h - 16]], theme.soft, 1, [2, 4]);
  if (state === "made" && frame.rate) disc(c, X(E), Y(frame.rate), 4, theme.strong);
  const name1 = (v) => (v < 0.1 ? `${+(1000 * v).toPrecision(3)} MeV` : `${+v.toPrecision(4)} GeV`);
  words(c, name1(from), 10, h - 3, theme.soft, { size: 10 });
  words(c, name1(to), w - 10, h - 3, theme.soft, { size: 10, align: "right" });
  if (!trace.length) words(c, "The rates that you find are kept here.", w / 2, h / 2, theme.soft, { align: "center" });
  return undefined;
}
/** Along the foot of a level's board: the rate, and how far that is from the best there is. */
function score(c, state, { board: [x, y, w, h], shelf }) {
  const { frame, theme, t, still } = state;
  const u = still || !frame.done ? 9 : t - frame.done.at;
  const [a, b, wide] = [x + 14, y + h - (shelf[3] ? 30 : 11), w - 28];
  words(c, frame.read, a, b - 9, theme.strong, { size: 15, bold: true });
  if (frame.rate) words(c, `${frame.share >= 0.995 ? "the best there is" : `${frame.share < 1e-4 ? "less than 0.01" : +(100 * frame.share).toPrecision(2)}% of the best`}`, a + wide, b - 9, theme.soft, { align: "right" });
  c.fillStyle = theme.line;
  c.fillRect(a, b, wide, 6);
  c.fillStyle = theme.strong;
  c.fillRect(a, b, wide * clamp(frame.share), 6);
  // Each star that is reached springs up, one after the other.
  if (shelf[3]) [0, ...frame.steps].forEach((s, i) => {
    const v = u - 0.25 * i;
    const on = frame.stars > i && v > 0;
    star(c, a + max(wide * s, 7), b + 17, 6 * (on ? 1 + 1.6 * Math.exp(-5 * v) * abs(Math.cos(7 * v)) : 1), theme, on);
  });
}
const trayCell = (id, { kinds, tray, cell, across }) => {
  const i = kinds.indexOf(id);
  return [tray[0] + (i % across) * cell[0], tray[1] + floor(i / across) * cell[1]];
};

// --- the processes --------------------------------------------------------------------------------------------------------------
export function processPlaces(state) {
  const [x, y, w, h] = room(state);
  const n = state.frame.cards.length;
  const wide = w > 1.15 * h && (w >= 560 || h < 300);
  const arrows = state.frame.arrows && h >= 300 ? 1 : 0;
  if (wide) {
    const left = min(0.46 * w, 520);
    const cols = n <= 2 ? n : n <= 4 ? 2 : 3;
    const rows = ceil(n / cols);
    const top = arrows ? 0.6 * h : h;
    const cell = [(left - 8) / cols, min((top - 18) / rows, 0.72 * ((left - 8) / cols))];
    return { cards: [x + 8, y + 18], cols, cell, arrows: [x + 8, y + 18 + rows * cell[1] + 26, left - 12, h - rows * cell[1] - 48], chart: [x + left + 14, y, w - left - 24, h], wide };
  }
  const cols = n <= 3 ? n : n === 4 ? 4 : ceil(n / 2);
  const rows = ceil(n / cols);
  const cell = [(w - 16) / cols, min(0.7 * ((w - 16) / cols), (0.34 * h) / rows)];
  const under = y + 16 + rows * cell[1];
  const low = arrows ? 0.27 * h : 0;
  return { cards: [x + 8, y + 16], cols, cell, arrows: [x + 8, under + 22, w - 16, low - 22], chart: [x + 4, under + low + 4, w - 12, y + h - under - low - 4], wide };
}
const cardAt = (i, { cards, cols, cell }) => [cards[0] + (i % cols) * cell[0], cards[1] + floor(i / cols) * cell[1], cell[0] - 6, cell[1] - 6];
const tint = ([re, im], theme) => css(phaseColour(re, im), theme.light ? 0.62 : 1);

function processes(c, state) {
  const { frame, theme, t, still } = state;
  const it = processPlaces(state);
  const phase = still ? 0.2 : t * 0.7;
  words(c, frame.heading, it.cards[0], it.cards[1] - 6, theme.soft);
  frame.cards.forEach((board, i) => {
    const box = cardAt(i, it);
    const on = frame.on[i];
    const has = hasTerm(state, () => termsOn(board).terms);
    c.strokeStyle = has ? theme.strong : on ? theme.rule : theme.line;
    c.lineWidth = has ? 1.8 : 1;
    c.strokeRect(...box);
    const size = clamp(min(box[2] / 210, box[3] / 130)) * 0.4 + 0.42;
    const label = frame.captions?.[i];
    const geo = place(board, [box[0] + 3, box[1] + 5, box[2] - 6, box[3] - 10 - (label ? 13 : 0)], size);
    drawBoard(c, geo, theme, { phase, colour: on ? theme.ink : theme.line, loose: false, names: box[2] > 92, inner: !board.quiet });
    if (label && box[3] > 46) words(c, label, box[0] + box[2] / 2, box[1] + box[3] - 6, on ? theme.soft : theme.rule, { size: 11, align: "center" });
  });
  if (frame.arrows && it.arrows[3] > 40) chain(c, it.arrows, frame, theme);
  state.plot(c, it.chart, theme);
}
/** A board with places of its own for its outer lines, or in the usual way. */
function place(board, box, size) {
  if (!board.places) return geometry(board, box, { size, named: box[2] > 84 });
  const vertices = [...board.vertices];
  return geometry({ ...board, vertices }, box, { size, named: true, places: board.places });
}

/** The arrows of all diagrams, end to end, and their sum. */
export function chain(c, [x, y, w, h], { arrows, on, names }, theme, { title = true, empty = "No diagram is left." } = {}) {
  if (title) words(c, "Their arrows, end to end", x, y - 8, theme.soft);
  const pts = [[0, 0]];
  arrows.forEach(([re, im], i) => on[i] && pts.push([pts.at(-1)[0] + re, pts.at(-1)[1] + im]));
  const every = arrows.reduce((s, [re, im]) => s + hypot(re, im), 0);
  if (pts.length < 2 || !every) return words(c, empty, x + w / 2, y + h / 2, theme.soft, { align: "center" });
  const [xs, ys] = [pts.map((p) => p[0]), pts.map((p) => p[1])];
  const [x0, x1, y0, y1] = [min(...xs), max(...xs), min(...ys), max(...ys)];
  // Arrows along one line would cover each other, so each stands a little below the last.
  const flat = y1 - y0 < 0.12 * (x1 - x0);
  const n = pts.length - 1;
  const shown = arrows.map((a, i) => [a, i]).filter(([, i]) => on[i]);
  const step = flat ? min((h - 26) / (n + 1), 26) : 0;
  const side = flat ? 14 + 6.4 * max(...shown.map(([, i]) => names[i].length), 3) : 30; // for the names
  const scale = min((w - side - 8) / max(x1 - x0, 1e-300), flat ? Infinity : (h - 24) / max(y1 - y0, 1e-300));
  const at = ([a, b], k) => [x + (w - side) / 2 + (a - (x0 + x1) / 2) * scale, y + h / 2 - (b - (y0 + y1) / 2) * scale + (flat ? (k - (n - 1) / 2 - 0.5) * step : 0)];
  shown.forEach(([a, i], k) => {
    const [p, q] = [at(pts[k], k), at(pts[k + 1], k)];
    const long = hypot(q[0] - p[0], q[1] - p[1]);
    if (flat && k) polyline(c, [at(pts[k], k - 1), p], theme.line, 1);
    if (long > 1.5) arrow(c, p, q, tint(a, theme), 2.5);
    if (long > 16 || flat) words(c, names[i], flat ? max(p[0], q[0]) + 7 : (p[0] + q[0]) / 2 + 6, flat ? p[1] + 4 : (p[1] + q[1]) / 2 - 7, long < 1.5 ? theme.rule : theme.soft, { size: 11 });
  });
  const [p, q] = [at([0, 0], n), at(pts.at(-1), n)];
  if (flat) polyline(c, [at(pts.at(-1), n - 1), q], theme.line, 1);
  if (hypot(q[0] - p[0], q[1] - p[1]) > 1.5) arrow(c, p, q, theme.strong, 3.2);
  else disc(c, ...p, 2.5, theme.strong);
  if (flat) words(c, "sum", max(p[0], q[0]) + 7, p[1] + 4, theme.ink, { size: 11 });
}
function arrow(c, [x0, y0], [x1, y1], colour, wide) {
  const l = hypot(x1 - x0, y1 - y0);
  const [ux, uy] = [(x1 - x0) / l, (y1 - y0) / l];
  const head = min(11, 0.6 * l);
  polyline(c, [[x0, y0], [x1 - 0.8 * head * ux, y1 - 0.8 * head * uy]], colour, wide);
  c.beginPath();
  c.moveTo(x1, y1);
  c.lineTo(x1 - head * ux - 0.45 * head * uy, y1 - head * uy + 0.45 * head * ux);
  c.lineTo(x1 - head * ux + 0.45 * head * uy, y1 - head * uy - 0.45 * head * ux);
  c.closePath();
  c.fillStyle = colour;
  c.fill();
}

/** More points between those of a curve, so that it bends smoothly on logarithmic axes: a cubic through them that never overshoots. */
export function smooth(points, more = 5) {
  const p = points.filter(([, y]) => y > 0).map(([x, y]) => [log10(x), log10(y)]);
  const n = p.length;
  if (n < 3) return points;
  const slope = p.slice(1).map((q, i) => (q[1] - p[i][1]) / (q[0] - p[i][0]));
  const m = p.map((_, i) => {
    if (i === 0 || i === n - 1) return slope[min(i, n - 2)];
    const [a, b] = [slope[i - 1], slope[i]];
    if (a * b <= 0) return 0;
    const [h, k] = [p[i][0] - p[i - 1][0], p[i + 1][0] - p[i][0]];
    return (3 * (h + k)) / ((2 * k + h) / a + (k + 2 * h) / b);
  });
  return [...slope.flatMap((_, i) => Array.from({ length: more }, (__, j) => {
    const u = j / more;
    const h = p[i + 1][0] - p[i][0];
    const y = (1 + 2 * u) * (1 - u) ** 2 * p[i][1] + u * (1 - u) ** 2 * h * m[i] + u * u * (3 - 2 * u) * p[i + 1][1] + u * u * (u - 1) * h * m[i + 1];
    return [10 ** (p[i][0] + u * h), 10 ** y];
  })), points.filter(([, y]) => y > 0).at(-1)];
}
/**
 * A chart in a rectangle. `x` and `y` are { from, to, name, log }, `curves` a list of { points, colour, width, dash, name }, `dots` of [x, y, error], and `mark` an x that a line
 * is drawn at, with `value` a dot on it. `names` are put over or under curves, near an x called `end`.
 */
export function chart(c, [x, y, w, h], theme, { x: across, y: up, curves, dots = [], mark = null, value = null, names = null }) {
  c.font = `11px ${SANS}`;
  const box = [x + 50, y + 22, w - 62, h - 60];
  const scale = ({ from, to, log }, a, long) => (log ? (v) => a + ((log10(max(v, 1e-300)) - log10(from)) / (log10(to) - log10(from))) * long : (v) => a + ((v - from) / (to - from)) * long);
  const X = scale(across, box[0], box[2]);
  const Y = scale(up, box[1] + box[3], -box[3]);
  const ticks = (a, long) => {
    if (a.ticks) return a.ticks;
    if (!a.log) return even(a.from, a.to, long > 250 ? 5 : 3);
    const n = log10(a.to / a.from);
    if (n < 2.4 && a.from >= 0.01) return ratios(a.from, a.to).filter(([v]) => n < 1.6 || /^[15]/.test(v.toExponential()));
    const [p, q] = [ceil(log10(a.from) - 1e-9), floor(log10(a.to) + 1e-9)];
    const every = ceil((q - p + 1) / (long > 250 ? 7 : 5));
    return decades(p, q).filter((_, i) => i % every === 0).map(([v]) => [v, abs(log10(v)) < 3.5 && a.plain ? String(+v.toPrecision(2)) : power(Math.round(log10(v)))]);
  };
  axes(c, theme, box, { bottom: { at: X, ticks: ticks(across, box[2]), name: across.name }, left: { at: Y, ticks: ticks(up, box[3]), name: up.name } });
  c.save();
  c.beginPath();
  c.rect(...box);
  c.clip();
  if (mark !== null) polyline(c, [[X(mark), box[1]], [X(mark), box[1] + box[3]]], theme.soft, 1, [3, 4]);
  for (const { points, colour, width = 2, dash = [] } of curves) {
    const p = points.filter(([, v]) => Number.isFinite(v) && (!up.log || v > 0));
    if (p.length > 1) polyline(c, p.map(([a, b]) => [X(a), min(max(Y(b), box[1] - 50), box[1] + box[3] + 50)]), colour, width, dash);
  }
  for (const [a, b, e] of dots) {
    if (e) polyline(c, [[X(a), Y(b + e)], [X(a), Y(max(b - e, up.log ? up.from : -Infinity))]], theme.ink, 1.2);
    disc(c, X(a), Y(b), 2.8, theme.paper, theme.ink, 1.4);
  }
  if (value !== null && mark !== null && (!up.log || value > 0)) disc(c, X(mark), Y(value), 4.5, theme.strong);
  c.restore();
  for (const { points, end, up: high, colour, name } of names ?? []) {
    const [a, b] = points.reduce((p, q) => (abs(q[0] - end) < abs(p[0] - end) ? q : p));
    words(c, name, X(a), Y(b) + (high ? -7 : 15), colour, { size: 11, align: "center" });
  }
  const named = curves.filter((k) => k.name);
  c.font = `11px ${SANS}`;
  if (named.length) legend(c, theme, named.map((k) => [k.name, k.colour, k.width ?? 2, k.dash ?? []]), [box[0], y + 13, box[2] + 10]);
  return { X, Y, box };
}

// --- the vertices ---------------------------------------------------------------------------------------------------------------
const ofSector = (s, from = 0, to = 9) => VERTICES.filter((v) => v.sector === s).map((v) => v.id).slice(from, to);
/** The vertices in rows of four or of seven, with a title over each kind. */
const TILES = {
  4: [[[ofSector("qcd"), "The strong force"], [ofSector("qed"), "Electromagnetism"]], [[ofSector("weak"), "The weak force on matter"], [ofSector("gauge", 0, 2), "Weak bosons among themselves"]], [[ofSector("gauge", 2)]], [[ofSector("higgs", 0, 4), "The Higgs field"]], [[ofSector("higgs", 4)]]],
  7: [[[ofSector("weak"), "Weak force"], [ofSector("qcd"), "Strong force"], [ofSector("qed"), "Electromagnetism"]], [[ofSector("gauge"), "Weak bosons among themselves"]], [[ofSector("higgs"), "The Higgs field"]]],
};
export function galleryPlaces(state) {
  const [x, y, w, h] = room(state);
  if (h < 300) return { cells: [], wide: false, sheet: [x + 8, y, w - 16, h] }; // no room for more than the one that is picked
  const wide = w > 1.15 * h && w >= 560;
  const grid = wide ? [x + 8, y, 0.5 * w - 8, h] : [x + 8, y, w - 16, 0.5 * h];
  const rows = wide ? TILES[4] : TILES[7];
  const cols = wide ? 4 : 7;
  const heads = rows.map((row) => (row.some(([, name]) => name) ? 17 : 0));
  const high = (grid[3] - heads.reduce((a, v) => a + v, 0)) / rows.length;
  const cell = [grid[2] / cols, min(high, 1.1 * (grid[2] / cols) + 12)];
  const cells = [];
  const titles = [];
  let top = grid[1];
  rows.forEach((row, r) => {
    let i = 0;
    top += heads[r];
    for (const [kinds, name] of row) {
      if (name) titles.push([name, grid[0] + i * cell[0], top - 5]);
      for (const id of kinds) cells.push([id, [grid[0] + i++ * cell[0], top, cell[0] - 5, cell[1] - 5]]);
    }
    top += cell[1];
  });
  return { grid, cells, titles, wide, sheet: wide ? [x + 0.53 * w, y, 0.47 * w - 10, h] : [x + 8, y + 0.52 * h, w - 16, 0.48 * h] };
}
function vertices(c, state) {
  const { frame, params, theme, t, still } = state;
  const it = galleryPlaces(state);
  const phase = still ? 0.2 : t * 0.7;
  for (const [name, x, y] of it.titles ?? []) words(c, name, x, y, theme.soft, { size: it.wide ? 12 : 11 });
  for (const [id, [x, y, w, h]] of it.cells) {
    const on = id === params.vertex;
    c.strokeStyle = on || hasTerm(state, () => [id]) ? theme.strong : theme.line;
    c.lineWidth = on ? 1.6 : 1;
    c.strokeRect(x, y, w, h);
    const named = h > 62;
    drawVertex(c, id, [x + w / 2, y + h / 2 - (named ? 8 : 0)], min(0.34 * w, named ? 0.3 * h : 0.38 * h), theme, { size: 0.42 + 0.3 * clamp((h - 40) / 80), colour: on ? theme.strong : theme.ink });
    if (named) words(c, vertexOf(id).name, x + w / 2, y + h - 8, on ? theme.ink : theme.soft, { size: w > 80 ? 12 : 10, align: "center" });
  }
  // The one that is picked, with what its lines carry
  const [x, y, w, h] = it.sheet;
  const { line } = frame;
  const v = vertexOf(params.vertex);
  const beside = !it.wide;
  const said = [["Rule", v.rule], ["In the Lagrangian", v.term]];
  const rowsHigh = (line.length + 2) * 18;
  const below = said.length * (beside ? 21 : 44) + 6;
  const picture = beside ? [x, y, 0.42 * w, h - below] : [x, y, w, max(h - rowsHigh - below - 14, 90)];
  drawVertex(c, v.id, [picture[0] + picture[2] / 2, picture[1] + picture[3] / 2], min(0.32 * picture[2], 0.36 * picture[3], 110), theme, { line, phase, size: beside ? 0.8 : 1 });
  const from = beside ? [x + 0.46 * w, y + 14, 0.54 * w] : [x + 0.04 * w, y + picture[3] + 6, 0.92 * w];
  said.forEach(([name, text], i) => {
    const down = y + h - below + (beside ? 21 * i + 16 : 44 * i + 16);
    words(c, name, beside ? x : from[0] + 0.04 * from[2], down, theme.soft, { size: 11 });
    if (beside) formula(c, text, x + 100, down, { size: 14, colour: theme.strong, align: "left", most: w - 104 });
    else formula(c, text, from[0] + 0.04 * from[2], down + 22, { size: 17, colour: theme.strong, align: "left", most: 0.94 * from[2] });
  });
  const cols = ["enters", "charge", "B", "L", "colour"];
  const at = (i) => from[0] + (i ? 0.28 + 0.16 * i : 0.04) * from[2];
  cols.forEach((name, i) => words(c, name, at(i), from[1] + 4, theme.soft, { size: 11, align: i ? "center" : "left" }));
  const third = (q) => (abs(q) < 1e-9 ? "0" : `${q > 0 ? "+" : "−"}${abs(abs(q) - 1) < 1e-9 ? "1" : `${Math.round(3 * abs(q))}/3`}`);
  const tone = { 1: "–", 3: "colour", "-3": "anti", 8: "both" };
  line.forEach((code, r) => {
    const q = charges(code);
    const high = from[1] + 24 + 18 * r;
    lettered(c, letters(code), at(0) + 4, high - 4, { size: 15, colour: theme.ink, align: "left" });
    [third(q.Q), third(q.B), third(q.L), tone[q.colour]].forEach((s, i) => words(c, s, at(i + 1), high, theme.ink, { size: 12, align: "center" }));
  });
  const end = from[1] + 24 + 18 * line.length;
  polyline(c, [[from[0], end - 12], [from[0] + from[2], end - 12]], theme.rule, 1);
  ["together", ...["Q", "B", "L"].map((k) => third(line.reduce((s, code) => s + charges(code)[k], 0))), "none"].forEach((s, i) => words(c, s, at(i), end + 3, theme.strong, { size: 12, align: i ? "center" : "left" }));
}

// --- the particles --------------------------------------------------------------------------------------------------------------
const GRID = [["u", "c", "t", "g"], ["d", "s", "b", "A"], ["ve", "vm", "vt", "Z"], ["e", "m", "l", "W"]];
export function tablePlaces(state) {
  const [x, y, w, h] = room(state);
  const small = h < 300;
  const wide = w > 1.15 * h && (w >= 560 || small);
  const box = wide ? [x + 8, y + 16, 0.56 * w - 8, h - 20] : [x + 8, y + 16, w - 16, 0.56 * h - 16];
  const cell = [box[2] / 5, box[3] / 4];
  const cells = GRID.flatMap((row, r) => row.map((id, i) => [id, [box[0] + i * cell[0], box[1] + r * cell[1], cell[0] - 5, cell[1] - 5]]));
  cells.push(["H", [box[0] + 4 * cell[0], box[1] + 1.5 * cell[1], cell[0] - 5, cell[1] - 5]]);
  return { cells, cell, box, wide, small, sheet: wide ? [x + 0.59 * w, y, 0.41 * w - 10, h] : [x + 8, y + 0.58 * h, w - 16, 0.42 * h] };
}
export const meets = (id) => new Set(VERTICES.filter((v) => v.legs.length === 3).flatMap((v) => v.lines).filter((l) => l.some((code) => kindOf(code).id === id)).flatMap((l) => {
  const rest = l.map((code) => kindOf(code).id);
  rest.splice(rest.indexOf(id), 1);
  return rest;
}));
export const massOf = (m) => (m === 0 ? "none" : m < 1e-3 ? `${(1e6 * m).toPrecision(3)} keV` : m < 1 ? `${+(1e3 * m).toPrecision(3)} MeV` : `${+m.toPrecision(4)} GeV`);
/** The vertices with three lines that a particle has, each with it in one of its places. */
export const ofParticle = (id) => VERTICES.filter((v) => v.legs.length === 3).flatMap((v) => {
  const line = v.lines.find((l) => l.some((code) => kindOf(code).id === id));
  return line ? [[v.id, line]] : [];
});
export function stampPlaces(state) {
  const { sheet: [x, y, w, h], wide, small } = tablePlaces(state);
  if (small) return [];
  const list = ofParticle(state.params.particle);
  const top = wide ? y + 152 : y + 8;
  const [left, across] = wide ? [x, w] : [x + 0.44 * w, 0.56 * w];
  const cols = min(3, list.length);
  const rows = ceil(list.length / 3);
  const cell = [across / 3, min((y + h - top) / rows, wide ? 0.95 * (across / 3) : 96)];
  return list.map(([id, line], i) => [id, line, [left + (i % 3) * cell[0] + ((3 - cols) * cell[0]) / 2, top + floor(i / 3) * cell[1], cell[0] - 5, cell[1] - 5]]);
}
function particles(c, state) {
  const { params, theme } = state;
  const it = tablePlaces(state);
  const near = meets(params.particle);
  ["first", "second", "third", "forces"].forEach((s, i) => words(c, s, it.box[0] + (i + 0.5) * it.cell[0] - 2, it.box[1] - 6, theme.soft, { size: 11, align: "center" }));
  const { hand, side } = params;
  const anti = side === "anti";
  for (const [id, [x, y, w, h]] of it.cells) {
    const p = kindOf(id);
    const half = p.spin === 1 / 2;
    const there = !half || exists(id, hand, side);
    const on = id === params.particle;
    const lit = on || near.has(id);
    if (on) {
      c.fillStyle = theme.well;
      c.fillRect(x, y, w, h);
    }
    c.strokeStyle = on || hasTerm(state, () => termsWith(id)) ? theme.strong : lit ? theme.soft : theme.line;
    c.lineWidth = on ? 2 : 1;
    if (!there) c.setLineDash([3, 4]);
    c.strokeRect(x, y, w, h);
    c.setLineDash([]);
    const hue = there && theme.hue?.line(id === "W" ? "W+" : id);
    if (hue) {
      c.fillStyle = hue;
      c.fillRect(x + 1, y + 1, w - 2, h > 40 ? 4 : 3);
    }
    const colour = !there ? theme.rule : lit ? theme.ink : theme.bar;
    const big = min(30, 0.42 * h);
    lettered(c, half && anti ? letters(`${id}~`) : half && p.kind === "lepton" ? p.name : letters(id === "W" ? "W" : id), x + w / 2, y + h / 2 - (h > 52 ? 8 : 2), { size: big, colour: on && there ? theme.strong : colour });
    if (half && there && chosenHand(hand, side) && h > 34) words(c, "W", x + w - 5, y + 13, lit ? theme.ink : theme.soft, { size: min(11, 0.15 * w), align: "right", bold: true });
    if (h > 52) words(c, there ? massOf(p.mass) : "not there", x + w / 2, y + h - 9, lit ? theme.soft : theme.rule, { size: min(11, 0.135 * w), align: "center" });
  }
  // The one that is picked
  const p = kindOf(params.particle);
  const [x, y, w] = it.sheet;
  const half = p.spin === 1 / 2;
  const sign = half && anti ? -1 : 1;
  const rows = [["Charge", p.id === "W" ? "+1 or −1" : p.Q ? `${sign * p.Q > 0 ? "+" : "−"}${abs(p.Q) === 1 ? "1" : `${Math.round(3 * abs(p.Q))}/3`}` : "0"], ["Mass", massOf(p.mass)], ["Spin", p.spin === 1 / 2 ? "½" : String(p.spin)], ["Colours", p.colours === 1 ? "none" : String(p.colours)]];
  if (half) rows.push([it.small || !it.wide ? "T₃" : "Weak charge T₃", !exists(p.id, hand, side) ? "none like this" : chosenHand(hand, side) ? `${sign * p.T3 > 0 ? "+½" : "−½"}` : `0${it.wide ? ", so no W" : ""}`]);
  else if (p.id === "H") rows.push(["Meets itself", "yes"]);
  else rows.push(["Meets itself", p.id === "g" ? "yes" : p.id === "W" ? "yes" : "no"]);
  lettered(c, half && anti ? letters(`${p.id}~`) : p.kind === "lepton" ? p.name : letters(p.id === "W" ? "W" : p.id), x + 14, y + 22, { size: 30, colour: theme.strong });
  words(c, half ? `${(it.wide ? w : 0.44 * w) > 250 ? `${hand}-handed ` : ""}${calling(p.id, side, NAMES)}` : NAMES[p.id], x + 40, y + 26, theme.ink, { size: it.wide || !(half && anti) ? 14 : 12 });
  rows.forEach(([k, s], i) => {
    words(c, k, x, y + 56 + 18 * i, theme.soft);
    words(c, s, x + (it.wide && !it.small ? 104 : 74), y + 56 + 18 * i, theme.ink);
  });
  if (it.wide && !it.small) words(c, "Its vertices with three lines", x, y + 146, theme.soft, { size: 11 });
  for (const [id, line, [a, b, wd, hi]] of stampPlaces(state)) {
    c.strokeStyle = theme.line;
    c.lineWidth = 1;
    c.strokeRect(a, b, wd, hi);
    drawVertex(c, id, [a + wd / 2, b + hi / 2], min(0.27 * wd, 0.3 * hi), theme, { line: hi > 54 && wd > 100 ? line : null, codes: line, size: 0.6 });
  }
}
export const NAMES = {
  u: "up quark", d: "down quark", c: "charm quark", s: "strange quark", t: "top quark", b: "bottom quark", e: "electron", m: "muon", l: "tau", ve: "electron neutrino", vm: "muon neutrino", vt: "tau neutrino",
  g: "gluon", A: "photon", Z: "Z boson", W: "W boson", H: "Higgs boson",
};
/** All masses on one axis, in the panel. */
export function masses(c, { params, w, h, theme }) {
  const list = PARTICLES.filter((p) => p.mass);
  const X = (m) => 14 + ((log10(m) + 3.6) / 6.1) * (w - 28);
  const base = h - 20;
  polyline(c, [[8, base], [w - 8, base]], theme.rule, 1);
  for (const [v, s] of [[1e-3, "1 MeV"], [1, "1 GeV"], [100, "100"]]) {
    polyline(c, [[X(v), base], [X(v), base + 4]], theme.rule, 1);
    words(c, s, X(v), h - 5, theme.soft, { size: 10, align: "center" });
  }
  const last = [];
  for (const p of [...list].sort((a, b) => a.mass - b.mass)) {
    const at = X(p.mass);
    let row = 0;
    while (last[row] > at - 15) row++;
    last[row] = at;
    const on = p.id === params.particle;
    const y = base - 9 - 15 * row;
    polyline(c, [[at, base], [at, y + 7]], theme.hue ? lineIn(theme, theme.ink, p.id === "W" ? "W+" : p.id) : on ? theme.strong : theme.line, theme.hue ? 2 : 1);
    lettered(c, p.kind === "lepton" ? p.name : letters(p.id === "W" ? "W" : p.id), at, y, { size: on ? 16 : 13, colour: on ? theme.strong : theme.soft });
  }
}

// --- all of them ----------------------------------------------------------------------------------------------------------------
/** The large picture. `state.plot(c, box, theme)` draws the chart of the second view. */
export function draw(c, state) {
  ({ sandbox, levels: sandbox, processes, vertices, particles })[state.params.view](c, state);
}

/** Whether the term of the Lagrangian that is pointed at is among those of a thing. */
const hasTerm = ({ keep }, terms) => Boolean(keep.over?.term) && terms().includes(keep.over.term);
/** The terms of the card, tile or particle at a point, as { terms }, or null. */
export function pointed(p, state) {
  const { view } = state.params;
  const hit = (cells) => cells.find(([, box]) => inside(p, box))?.[0];
  if (view === "processes") {
    const it = processPlaces(state);
    const card = state.frame.cards.find((_, i) => inside(p, cardAt(i, it)));
    return card ? { terms: termsOn(card).terms } : null;
  }
  const id = view === "vertices" ? hit(galleryPlaces(state).cells) : view === "particles" ? hit(tablePlaces(state).cells) : null;
  return id ? { terms: view === "vertices" ? [id] : termsWith(id) } : null;
}

const press = {
  levels(p, state, view) {
    const there = mapPlaces(state).find(([, box]) => inside(p, box));
    if (there) {
      if (there[0] !== state.params.level) view.set({ level: there[0] });
      return true;
    }
    const beam = state.frame.book ? -1 : beamPlaces(state).findIndex((box) => inside(p, box));
    if (beam < 0) return press.sandbox(p, state, view);
    if (beam !== state.frame.beam) view.act("feed", beam);
    return true;
  },
  sandbox(p, state, view) {
    const it = sandboxPlaces(state);
    const on = onSheet(p, state.keep);
    if (on?.page) {
      state.keep.page = on.page;
      return true;
    }
    if (it.paper && (inside(p, it.paper) || (state.keep.covered && inside(p, it.board)))) {
      state.keep.pick = on && JSON.stringify(on) !== JSON.stringify(state.keep.pick) ? on : null;
      return true;
    }
    Object.assign(state.keep, { pick: null, over: null });
    if (!state.frame.mine) view.act("take");
    const kind = cellAt(p, it);
    if (kind) {
      state.keep.hold = { kind, x: p.x, y: p.y };
      return true;
    }
    if (!inside(p, it.board)) return false;
    if (state.frame.done && !state.frame.level) view.act("next");
    if (!state.frame.mine) return true;
    const what = under(geometry(state.frame.shown ?? state.frame.board, it.field), p.x, p.y, p.touch ? 26 : 16);
    if (!what) return p.touch ? "loose" : false;
    const out = what.line === undefined ? null : state.frame.shown?.joins[what.line]?.find(([id]) => id.startsWith("q"));
    if (out) { // a line that a level drew out to the side is loose in truth
      what.end = state.frame.shown.joins[what.line].find((e) => e !== out);
      delete what.line;
    }
    state.keep.hold = { ...what, x: p.x, y: p.y, x0: p.x, y0: p.y };
    return true;
  },
  processes(p, state, view) {
    const it = processPlaces(state);
    const i = state.frame.cards.findIndex((_, k) => inside(p, cardAt(k, it)));
    if (i < 0 || !state.frame.switches) return false;
    if (state.params.process === "moment") view.set({ loops: i + 1 });
    else {
      const on = state.frame.on.map((v, k) => (k === i ? !v : v));
      view.set({ diagrams: [1, 2, 3, 4, 5, 6, 7].filter((n) => n > on.length || on[n - 1]).join("+") || "none" });
    }
    return true;
  },
  vertices(p, state, view) {
    const hit = galleryPlaces(state).cells.find(([, box]) => inside(p, box));
    if (hit) view.set({ vertex: hit[0] });
    return Boolean(hit);
  },
  particles(p, state, view) {
    const cell = tablePlaces(state).cells.find(([, box]) => inside(p, box));
    if (cell) view.set({ particle: cell[0] });
    const stamp = !cell && stampPlaces(state).find(([, , box]) => inside(p, box));
    if (stamp) view.set({ view: "vertices", vertex: stamp[0], ...(FERMIONS.includes(state.params.particle) ? { matter: state.params.particle } : {}) });
    return Boolean(cell || stamp);
  },
};
/** Whether there is something under a finger to drag in a view with a board: a particle beside it, or a piece on it. */
export const holds = (p, state) => {
  const { frame, keep } = state;
  const it = sandboxPlaces(state);
  if (it.paper && (inside(p, it.paper) || (keep.covered && inside(p, it.board)))) return false;
  if (cellAt(p, it)) return true;
  return Boolean(frame.mine && inside(p, it.board) && under(geometry(frame.shown ?? frame.board, it.field), p.x, p.y, 26));
};
export const hand = {
  cursor: "pointer",
  down: (p, state, view) => press[state.params.view](p, state, view),
  /** A mouse that only passes over: what it points at lights up with all that belongs to it. */
  over(p, state) {
    const { keep, frame } = state;
    if (!frame.equation) return false;
    const it = sandboxPlaces(state);
    let on = it.paper ? onSheet(p, keep) : null;
    if (on?.page) on = null;
    else if (!on && it.paper && !keep.covered && inside(p, it.board)) {
      const what = under(geometry(frame.shown ?? frame.board, it.field), p.x, p.y);
      if (what) on = what.vertex ? { vertex: what.vertex } : what.end ? { end: what.end } : { line: what.line };
    } else if (!on && it.paper && cellAt(p, it)) on = { term: cellAt(p, it) };
    if (JSON.stringify(on) === JSON.stringify(keep.over ?? null)) return false;
    keep.over = on;
    return true;
  },
  leave(p, state) {
    if (!state.keep.over) return false;
    state.keep.over = null;
    return true;
  },
  move(p, state) {
    const { hold } = state.keep;
    if (!hold) return false;
    Object.assign(hold, { x: p.x, y: p.y, went: hold.went || hypot(p.x - (hold.x0 ?? p.x), p.y - (hold.y0 ?? p.y)) > 5 || Boolean(hold.kind) });
    const it = sandboxPlaces(state);
    const size = [it.board[2] - 68, it.field[3]];
    const { board } = state.frame;
    const spot = placeOn(p, it.field);
    hold.offer = null;
    if (hold.kind && inside(p, it.board)) {
      const next = { ...board, vertices: [...board.vertices, { id: "new", kind: hold.kind, ...spot }] };
      hold.offer = state.frame.level ? dock(next, "new", size, levelOf(state.frame.level.id)) : reachOut(next, "new", size);
    }
    else if (hold.vertex && hold.went) hold.offer = { board: moved(board, hold.vertex, spot.x, spot.y), joined: 0 };
    return true;
  },
  up(p, state, view) {
    const { hold } = state.keep;
    state.keep.hold = null;
    if (!hold) return false;
    const it = sandboxPlaces(state);
    const size = [it.board[2] - 68, it.field[3]];
    const spot = placeOn(p, it.field);
    const home = inside(p, it.board);
    if (hold.kind) {
      if (home) view.act("put", hold.kind, spot.x, spot.y, size);
    } else if (hold.vertex) {
      if (!hold.went) {
        state.keep.pick = { vertex: hold.vertex };
        return true;
      }
      view.act(...(home ? ["move", hold.vertex, spot.x, spot.y, size] : ["remove", hold.vertex]));
    } else if (hold.end) {
      if (!hold.went) view.act("turn", hold.end);
      else {
        const geo = geometry(state.frame.board, it.field);
        const others = { ...geo, ends: geo.ends.filter((e) => e.end.join() !== hold.end.join()), board: { ...geo.board, vertices: geo.board.vertices.filter((v) => v.id !== hold.end[0]) }, lines: [] };
        const what = under(others, p.x, p.y, p.touch ? 34 : 24);
        if (what) view.act("join", hold.end, what.end ?? what.vertex);
      }
    } else if (hold.line !== undefined && !hold.went) view.act("cut", hold.line);
    return true;
  },
  cancel(p, state) {
    state.keep.hold = null;
  },
  key(name, state, view) {
    if (!["sandbox", "levels"].includes(state.params.view) || (name !== "Backspace" && name !== "Delete")) return false;
    view.act("back");
    return true;
  },
};
