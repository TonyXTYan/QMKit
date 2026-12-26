// The equation of the diagram on the board, and the Lagrangian that grows with it, beside the board or under it. The words come from diagram-equation.js. Each piece belongs
// to a vertex or a line, and pointing at one lights up the other.

import { SANS, polyline } from "../kit/draw.js";
import { LAGRANGIAN, equationOf, freeOf } from "./diagram-equation.js";
import { nameOf } from "./standard-model.js";
import { formula } from "./diagram-picture.js";
import { lineIn, termIn, vertexIn } from "./diagram-colours.js";

const { max, min } = Math;
const same = (a, b) => a === b || JSON.stringify(a) === JSON.stringify(b);

/** Where the sheet stands: `beside` the board, or under it in a strip. Null if there is no room. */
export function sheetPlace([x, y, w, h], tray) {
  if (h < 280) return null;
  if (w >= 820 && h - tray >= 330) {
    const wide = min(max(0.37 * w, 330), 560);
    return { beside: true, wide, high: 0 };
  }
  return { beside: false, wide: 0, high: min(max(0.2 * h, 84), 150) };
}

// --- setting formulas ------------------------------------------------------------------------------------------------------------
const widths = new WeakMap(); // for each canvas, how wide each word is
function wideOf(c, text, size) {
  if (!widths.has(c)) widths.set(c, new Map());
  const known = widths.get(c);
  const name = `${size} ${text}`;
  if (known.size > 3000) known.clear();
  if (!known.has(name)) known.set(name, formula(c, text, 0, 0, { size, align: "left", quiet: true }));
  return known.get(name);
}
const boxOf = (c, it, size) => (it.top ? (it.pre ? wideOf(c, it.pre, 1.3 * size) : 0) + max(wideOf(c, it.top, 0.94 * size), wideOf(c, it.low, 0.94 * size)) + 8 : wideOf(c, it.text, size));
/** Formulas one after the other in rows no wider than `wide`: { rows, high }. */
function flow(c, items, wide, size) {
  const rows = [];
  let row = null;
  for (const it of items) {
    const w = min(boxOf(c, it, size), wide);
    if (!row || row.w + w > wide) rows.push((row = { w: 0, items: [], high: 1.55 * size }));
    row.items.push({ it, x: row.w, w });
    row.w += w + (it.tight ? 0.1 : 0.42) * size;
    if (it.top) row.high = 2.5 * size;
  }
  return { rows, high: rows.reduce((s, r) => s + r.high, 0) };
}
/** The same, in the largest letters that fit. */
function fitted(c, items, [w, h], [most, least]) {
  for (let size = most; ; size -= 0.5) {
    const out = { ...flow(c, items, w, size), size };
    if (out.high <= h || size <= least) return out;
  }
}
function write(c, it, x, mid, w, size, colour) {
  if (!it.top) return void formula(c, it.text, x, mid + 0.32 * size, { size, colour, align: "left", most: w });
  const pre = it.pre ? wideOf(c, it.pre, 1.3 * size) : 0;
  if (pre) formula(c, it.pre, x, mid + 0.42 * size, { size: 1.3 * size, colour, align: "left" });
  const [from, wide] = [x + pre + 2, w - pre - 4];
  formula(c, it.top, from + wide / 2, mid - 0.34 * size, { size: 0.94 * size, colour, most: wide - 3 });
  formula(c, it.low, from + wide / 2, mid + 0.98 * size, { size: 0.94 * size, colour, most: wide - 3 });
  polyline(c, [[from, mid], [from + wide, mid]], colour, 1);
}

// --- what is lit -----------------------------------------------------------------------------------------------------------------
/** Everything that goes with one piece: the vertices, lines and loose ends of the board, and the terms of the Lagrangian. */
export function alike(of, geo) {
  const lit = { vertices: new Set(), lines: new Set(), ends: new Set(), terms: new Set() };
  if (!of || !geo) return lit;
  const vertex = (v) => lit.vertices.add(v.id) && lit.terms.add(v.kind);
  const line = (l) => lit.lines.add(l.n) && lit.terms.add(freeOf(l.code));
  if (of.term) {
    geo.board.vertices.filter((v) => v.kind === of.term).forEach(vertex);
    geo.lines.filter((l) => freeOf(l.code) === of.term).forEach(line);
    lit.terms.add(of.term);
  }
  if (of.vertex) geo.board.vertices.filter((v) => v.id === of.vertex).forEach(vertex);
  if (of.line !== undefined) geo.lines.filter((l) => l.n === of.line).forEach(line);
  if (of.end) {
    lit.ends.add(of.end.join(":"));
    const end = geo.ends.find((e) => same(e.end, of.end));
    if (end?.code) lit.terms.add(freeOf(end.code));
  }
  return lit;
}
const isLit = (of, lit) => Boolean(of) && ((of.vertex && lit.vertices.has(of.vertex)) || (of.line !== undefined && lit.lines.has(of.line)) || (of.end && lit.ends.has(of.end.join(":"))) || (of.term && lit.terms.has(of.term)));

// --- the sheet -------------------------------------------------------------------------------------------------------------------
const down = (n) => [...String(n)].map((d) => "₀₁₂₃₄₅₆₇₈₉"[d]).join("");
/** One line on what the equation is. */
function told(e, long) {
  if (!e) return "";
  if (!e.done) return e.pieces.length ? long && e.parts ? "Not whole yet: what is loose has no factor, and its index stays open." : long ? "Only what comes in and goes out so far. A vertex and a line add a factor each." : "" : "";
  if (e.loops) return `${long ? "A loop: its momentum ℓ can be anything, so all of it is added up. The lab writes this integral down, and has the result for a few." : "An integral over the loop. The lab has the result for a few."}${e.ghosts && long ? " A loop of gluons also needs its ghosts, which are left out here." : ""}`;
  if (e.of > 1) return long ? `This is one diagram of ${e.of}. For the rate the lab adds up all of them first, ${sum(e.of)}, and then squares.` : `One of ${e.of}. The rate is |${sum(e.of)}|².`;
  return e.of === 1 && long ? "The only diagram without loops, so the rate is |ℳ|²." : "";
}
const sum = (n) => (n > 4 ? `ℳ₁ + … + ℳ${down(n)}` : Array.from({ length: n }, (_, i) => `ℳ${down(i + 1)}`).join(" + "));
const leadOf = (e) => (e.done ? `iℳ${e.of > 1 && e.n ? down(e.n) : ""} =` : "iℳ = …");

const equations = new WeakMap(); // a board says the same as long as it is the same
export function equationFor(board, sides) {
  if (!equations.has(board)) equations.set(board, equationOf(board, sides ? ([id, i]) => sides[`${id}:${i}`] : undefined));
  return equations.get(board);
}

function text(c, s, x, y, wide, colour, { size = 12, most = 9, quiet = false } = {}) {
  c.font = `${size}px ${SANS}`;
  c.textAlign = "left";
  const rows = [];
  for (const word of s ? s.split(" ") : []) {
    const next = rows.length ? `${rows.at(-1)} ${word}` : word;
    if (rows.length && c.measureText(next).width <= wide) rows[rows.length - 1] = next;
    else rows.push(word);
  }
  c.fillStyle = colour;
  if (!quiet) rows.slice(0, most).forEach((row, i) => c.fillText(row, x, y + i * 1.35 * size));
  return min(rows.length, most) * 1.35 * size;
}

/** What writes rows of formulas and headings, and notes in `places` where each piece stands. `geo` is a board as drawn, from which each piece has its colour if the theme is `tinted`. */
function pen(c, theme, lit, places, geo = null) {
  const hued = (of, colour) => {
    if (!theme.hue || !of) return colour;
    if (of.term) return termIn(theme, colour, of.term);
    if (of.vertex) return vertexIn(theme, colour, geo?.board.vertices.find((v) => v.id === of.vertex)?.kind);
    return lineIn(theme, colour, of.end ? geo?.ends.find((e) => same(e.end, of.end))?.code ?? geo?.lines.find((l) => same(l.a, of.end) || same(l.b, of.end))?.code : geo?.lines[of.line]?.code);
  };
  const put = ({ rows, size }, left, top, colourOf, floor) => {
    let at = top;
    for (const row of rows) {
      if (at + row.high > floor + 1) break;
      for (const { it, x: dx, w: wide } of row.items) {
        const box = [left + dx - 2, at + 0.04 * row.high, wide + 4, 0.94 * row.high];
        if (isLit(it.of, lit)) {
          c.fillStyle = theme.veil(0.16);
          c.fillRect(...box);
        }
        write(c, it, left + dx, at + row.high / 2, wide, size, hued(it.of, isLit(it.of, lit) ? theme.strong : colourOf(it)));
        if (it.of) places.push([box, it.of]);
      }
      at += row.high;
    }
    return at;
  };
  const head = (s, left, top, on, more = "") => {
    c.font = `${on ? "600 " : ""}12px ${SANS}`;
    c.textAlign = "left";
    c.fillStyle = on ? theme.ink : theme.soft;
    c.fillText(s, left, top);
    const wide = c.measureText(s).width;
    c.font = `12px ${SANS}`;
    c.fillStyle = theme.soft;
    if (more) c.fillText(more, left + wide + 8, top);
    return wide + (more ? 8 + c.measureText(more).width : 0);
  };
  return { put, head };
}
/** Numbers in rows under a line that says what they are for, no higher than `high`, or nothing where that is too little. Returns how high it is. */
function table(c, { title, rows }, left, top, wide, high, theme) {
  const row = min(17, (high - 26) / rows.length);
  if (row < 11) return 0;
  let at = top + text(c, title, left, top + 12, wide, theme.ink, { most: 2 }) + 4;
  for (const [name, more, number, known, strong] of rows) {
    at += row;
    const colour = strong ? theme.strong : known ? theme.ink : theme.rule;
    if (name.startsWith("ℳ")) formula(c, name, left, at, { size: min(14, row), colour, align: "left" });
    c.textAlign = "left";
    c.font = `${strong ? "600 " : ""}${min(13, row)}px ${SANS}`;
    c.fillStyle = colour;
    if (!name.startsWith("ℳ")) c.fillText(name, left, at);
    c.fillText(number, left + 92, at);
    c.font = `${min(12, row)}px ${SANS}`;
    c.fillStyle = theme.soft;
    if (more) c.fillText(more, left + 30, at);
  }
  return at - top;
}
/** The whole Lagrangian as pieces to write, with the kinds of matter that ψ stands for. */
const allTerms = (matter) => [{ text: "ℒ =", of: null }, ...LAGRANGIAN.map(({ id, term }, i) => ({ text: `${i ? (term.startsWith("−") ? "− " : "+ ") : ""}${i ? term.replace(/^−/, "") : term}${id === "f" && matter.length ? `  (ψ = ${matter.map((f) => nameOf(f).replace("⁻", "")).join(", ")})` : ""}`, of: { term: id } }))];

/**
 * Draws the sheet into `box`. `lit` is from `alike`, `terms` and `matter` what has been used so far, `now` the terms on the board at this moment, and `page` which of them a
 * strip shows. `geo` is the board as drawn, and `value` its amplitude in words. `numbers` are those of all diagrams of the reaction, as { title, rows: [[name, more, number, known, strong], …] }, which stand under the equation beside a board, and on a page of their own in a strip. Returns the places that can be pressed: [[box, of], …], where `of` is a piece, a term, or { page }.
 */
export function drawSheet(c, [x, y, w, h], theme, { equation: e, lit, terms, matter, now, beside, page = "equation", geo = null, value = null, numbers = null }) {
  const places = [];
  const { put, head } = pen(c, theme, lit, places, geo);
  const [left, wide] = [x + 12, w - 24];
  const have = new Set([...terms, ...now]);
  const items = allTerms(matter);
  const tone = (it) => (!it.of ? theme.ink : now.includes(it.of.term) ? theme.ink : have.has(it.of.term) ? theme.soft : theme.rule);
  const count = `${have.size} of ${LAGRANGIAN.length} terms${have.size === LAGRANGIAN.length ? ": all of the Standard Model" : ""}`;
  const pieces = e ? [{ text: leadOf(e), of: null }, ...e.pieces.map((p) => ({ ...p, tight: true }))] : [];
  const shade = (it) => (it.wait ? theme.rule : theme.ink);
  const known = e?.where.length ? e.where.map((q, i) => ({ text: `${i ? "" : "with "}${q.text}${i < e.where.length - 1 ? "," : ""}`, of: q.of })) : [];

  if (beside) {
    const top = y + 16;
    head("This diagram", left, top, true);
    const note = told(e, true);
    const noted = text(c, note, left, 0, wide, theme.soft, { quiet: true });
    const mine = fitted(c, pieces, [wide, 0.42 * h - noted - 40], [17, 10]);
    let at = put(mine, left, top + 8, shade, y + 0.46 * h) + 2;
    if (known.length) at = put(fitted(c, known, [wide, 40], [14, 10]), left, at, () => theme.soft, y + 0.55 * h);
    at += text(c, note, left, at + 16, wide, theme.soft) + 16;
    // The numbers stand under it if the whole Lagrangian still has room below, and otherwise that of this diagram alone.
    const high = numbers ? table(c, numbers, left, at + 8, wide, y + h - at - 72 - flow(c, items, wide, 8).high, theme) : 0;
    if (high) at += high + 20;
    else if (value) at = put(fitted(c, [{ text: value, of: null }], [wide, 26], [16, 10]), left, at - 8, () => theme.strong, y + h) + 4;
    at = max(at, y + 0.36 * h);
    polyline(c, [[x, at], [x + w, at]], theme.line, 1);
    head("The Lagrangian that it needs", left, at + 20, true);
    text(c, count, left, at + 37, wide, theme.soft);
    put(fitted(c, items, [wide, y + h - at - 52], [15, 7]), left, at + 44, tone, y + h);
    return places;
  }
  let from = left;
  for (const [name, words] of [["equation", "Equation"], ...(numbers ? [["numbers", "Numbers"]] : []), ["lagrangian", "Lagrangian"]]) {
    const long = head(words, from, y + 16, name === page || (name === "equation" && page === "numbers" && !numbers), name === "lagrangian" ? count : "");
    places.push([[from - 11, y, long + 22, 26], { page: name }]);
    from += long + 22;
  }
  if (page === "numbers" && numbers) {
    table(c, numbers, left, y + 28, wide, h - 32, theme);
    return places;
  }
  if (page === "lagrangian") {
    put(fitted(c, items, [wide, h - 32], [14, 6.5]), left, y + 27, tone, y + h);
    return places;
  }
  const note = told(e, false);
  const row = [...pieces, ...known.map((k) => ({ ...k, soft: true })), ...(value ? [{ text: value, of: null }] : [])];
  const low = note ? 17 : 0;
  put(fitted(c, row, [wide, h - 30 - low], [16, 8]), left, y + 25, (it) => (it.soft ? theme.soft : shade(it)), y + h - low);
  if (low) text(c, note, left, y + h - 7, wide, theme.soft, { size: 11, most: 1 });
  return places;
}

/**
 * The Lagrangian by itself, for the views that have no board. `now` are the terms needed there and `had` others with a part in it, `note` is one line about them. Beside a
 * picture and when `open` it is the whole of it, and in a strip only what is needed. Returns places as `drawSheet` does.
 */
export function drawTerms(c, [x, y, w, h], theme, { lit, now, had, matter, note, beside, open }) {
  const places = [];
  const { put, head } = pen(c, theme, lit, places);
  const [left, wide] = [x + 12, w - 24];
  const count = `${now.length} of ${LAGRANGIAN.length} terms`;
  const tone = (it) => (!it.of || now.includes(it.of.term) ? theme.ink : had.includes(it.of.term) ? theme.soft : theme.rule);
  const all = allTerms(matter);
  if (beside) {
    head("The Lagrangian", left, y + 20, true, count);
    const top = y + 38 + text(c, note, left, y + 40, wide, theme.soft);
    put(fitted(c, all, [wide, y + h - top - 4], [17, 7]), left, top, tone, y + h);
    return places;
  }
  head("Lagrangian", left, y + 16, true, count);
  c.textAlign = "right";
  c.fillText(open ? "close" : "all of it", x + w - 12, y + 16);
  c.textAlign = "left";
  places.push([[x, y, w, 24], { page: open ? "closed" : "open" }]);
  if (open) {
    const top = y + 24 + text(c, note, left, y + 36, wide, theme.soft);
    put(fitted(c, all, [wide, y + h - top - 4], [16, 6.5]), left, top, tone, y + h);
    return places;
  }
  const items = all.filter((it) => !it.of || now.includes(it.of.term));
  put(fitted(c, items.map((it, i) => (i === 1 ? { ...it, text: it.text.replace(/^\+ /, "") } : it)), [wide, h - 24], [15, 6.5]), left, y + 22, tone, y + h);
  return places;
}
