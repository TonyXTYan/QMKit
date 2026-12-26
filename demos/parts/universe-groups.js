// All symmetry groups that a force can have, in one picture for demos/universe.js: the four families that never end, the five that belong to none, and U(1). For each its Dynkin
// diagram, how many bosons its force has, and whether it is another one under a second name. js/gauge.js knows the groups; this knows only how they are laid out.

import { SANS, SERIF, disc, polyline } from "../kit/draw.js";
import { group, representation } from "../../js/gauge.js";

const { ceil, floor, max, min } = Math;
export const RANKS = 8; // how far each family is shown
const row = (words, name, first = 1) => ({ words, cells: Array.from({ length: RANKS }, (_, k) => (k + 1 < first ? null : name(k + 1))) });
/** The rows, with a name for each number of charges from 1 to 8. */
const ROWS = [
  row("SU", (n) => `SU(${n + 1})`), row("SO, odd", (n) => `SO(${2 * n + 1})`), row("Sp", (n) => `Sp(${2 * n})`), row("SO, even", (n) => `SO(${2 * n})`),
  { words: "The five others", cells: [null, "G2", null, "F4", null, "E6", "E7", "E8"] },
];
/** Names that mean a group with a better-known one, as far as forces go. */
const SAME = { "SO(3)": "SU(2)", "Sp(2)": "SU(2)", "SO(5)": "Sp(4)", "SO(6)": "SU(4)", "SO(2)": "U(1)", "SO(4)": "SU(2) twice" };
export const isU1 = (name) => name === "U(1)" || name === "SO(2)";
const known = new Map();
/**
 * What there is to say about a group: `same`, the name it better goes by, or null, `bosons`, `smallest` the states of its smallest matter, `chiral` whether matter and its mirror image can differ, and
 * its diagram as `nodes`, 1 for a long root and 0 for a short one, and `bonds` as [one, other, lines].
 */
export function about(name) {
  if (!known.has(name)) known.set(name, look(name));
  return known.get(name);
}
function look(name) {
  if (isU1(name)) return { name, same: SAME[name] ?? null, bosons: 1, smallest: 1, chiral: true, rank: 1, nodes: [], bonds: [] };
  if (name === "SO(4)") return { name, same: SAME[name], bosons: 6, smallest: 4, chiral: false, rank: 2, nodes: [1, 1], bonds: [] };
  const g = group(name);
  const longest = max(...g.square.map(Number));
  const bonds = [];
  g.cartan.forEach((line, i) => line.forEach((v, j) => { if (i < j && v) bonds.push([i, j, v * g.cartan[j][i]]); }));
  const few = Array.from({ length: g.rank }, (_, i) => representation(g, Array(g.rank).fill(0).with(i, 1)));
  return { name, same: SAME[name] ?? null, bosons: g.dim, smallest: min(...few.map((r) => r.dim)), chiral: few.some((r) => r.kind === "complex"), rank: g.rank, nodes: g.square.map((v) => (Number(v) === longest ? 1 : 0)), bonds };
}
/** The group that a name stands for in the lab, to add it as a force, or null for one that is two. */
export const forceFor = (name) => (name === "SO(4)" ? null : isU1(name) ? "U(1)" : SAME[name] ?? name);

/** What is said of a group that is picked. */
export function told(name) {
  const it = about(name);
  if (name === "SO(4)") return "SO(4) is no group of one piece: it is SU(2) twice over. Add two forces with SU(2) and you have it.";
  if (it.same) return `${name} and ${it.same} are one symmetry with two names, as far as forces and what they do to matter go.`;
  if (name === "U(1)") return "U(1) turns a phase, and matter can feel it as much or as little as it likes: that is what a charge is. It has one boson, like the photon.";
  const size = `A force with the symmetry ${name} has ${it.bosons} bosons, and its smallest matter has ${it.smallest} states.`;
  if (name === "E8") return `${size} So matter is as large as the force itself, which is true of no other group.`;
  const known_ = { "SU(2)": " It is that of our weak force.", "SU(3)": " It is that of our strong force.", "SU(5)": " It is the smallest that our three forces fit into.", "SO(10)": " A whole family of our matter is one particle with 16 states under it.", E6: " Our three forces fit into it too." }[name] ?? "";
  return `${size}${known_} ${it.chiral ? "It can tell matter from its mirror image, as the forces of our universe do." : "Matter and its mirror image feel it alike, so by itself it can't be all there is to a universe like ours."}`;
}

// --- the picture -----------------------------------------------------------------------------------------------------------------
/** Where everything stands: each cell with its box, the strip at the bottom and the button in it. */
export function arranged({ w, h, head = 0, room = 0, hands, frame: { group: picked } }) {
  const [x, top, wide] = [w < 520 ? 6 : 16, head + (head ? 12 : 4), w - (w < 520 ? 12 : 32)];
  const high = h - top - room - 6;
  const strip = high > 230 ? (w < 520 ? 34 : 38) : 0;
  const names = w < 520 ? 0 : min(112, wide * 0.14); // the words of a row stand beside it, or above it on a phone
  const more = w < 520 ? 14 : 34;
  const cell = (wide - names - more) / RANKS;
  const title = 34;
  const rows = ROWS.length + 1;
  const tall = min((high - strip - title) / rows, 96);
  const from = top + title + max(0, (high - strip - title - rows * tall) / 3);
  const cells = [];
  const put = (name, k, r) => name && cells.push({ name, box: [x + names + k * cell, from + r * tall, cell, tall] });
  put("U(1)", 0, 0);
  ROWS.forEach((it, r) => it.cells.forEach((name, k) => put(name, k, r + 1)));
  const button = strip && hands && picked && forceFor(picked) ? [x + wide - 132, top + high - strip + 3, 132, strip - 6] : null;
  return { x, wide, top, names, cell, tall, from, title, more, strip: strip ? [x, top + high - strip, wide, strip] : null, cells, button };
}
const inside = ([x, y, w, h], p) => p.x >= x && p.y >= y && p.x <= x + w && p.y <= y + h;
/** What is under a point: a group's name, "add" for the button, or null. */
export function groupAt(state, p) {
  const on = arranged(state);
  if (on.button && inside(on.button, p)) return { add: true };
  const it = on.cells.find((c) => inside(c.box, p));
  return it ? { name: it.name } : null;
}
/** The next group that the arrow keys come to. */
export function groupBeside(name, key) {
  const grid = [["U(1)", ...Array(RANKS - 1).fill(null)], ...ROWS.map((r) => r.cells)];
  let r = grid.findIndex((cells) => cells.includes(name));
  if (r < 0) return "U(1)";
  let k = grid[r].indexOf(name);
  const [dr, dk] = { ArrowLeft: [0, -1], ArrowRight: [0, 1], ArrowUp: [-1, 0], ArrowDown: [1, 0] }[key];
  for (r += dr, k += dk; grid[r]?.[k] !== undefined; r += dr, k += dk) if (grid[r][k]) return grid[r][k];
  return name;
}
/** A Dynkin diagram in a box. Rings are long roots, dots short ones. */
function diagram(c, { nodes, bonds, rank, name }, [x, y, w, h], ink) {
  if (!nodes.length) return void disc(c, x + w / 2, y + h / 2, min(h * 0.3, 5), null, ink, 1.4); // a circle: a phase
  const above = name[0] === "E"; // the second node stands over the fourth
  const fork = /^SO\(\d*[02468]\)$/u.test(name) && rank > 3;
  const long = above ? rank - 1 : fork ? rank - 1 : rank;
  const step = min((w - 8) / max(long - 1, 1), 13);
  const r = min(step * 0.3, 3.2);
  const mid = y + h / 2 + (above ? h * 0.18 : 0);
  const at = (i) => {
    let [k, lift] = [i, 0];
    if (above) [k, lift] = i === 1 ? [2, -min(h * 0.42, step)] : [i === 0 ? 0 : i - 1, 0];
    else if (fork && i >= rank - 2) [k, lift] = [rank - 2, (i === rank - 1 ? 1 : -1) * min(h * 0.28, step * 0.7)];
    return [x + w / 2 + (k - (long - 1) / 2) * step, mid + lift];
  };
  for (const [i, j, lines] of bonds) {
    const [a, b] = [at(i), at(j)];
    const flat = a[1] === b[1];
    for (let k = 0; k < lines; k++) {
      const off = flat ? (k - (lines - 1) / 2) * max(r * 0.75, 1.4) : 0;
      polyline(c, [[a[0], a[1] + off], [b[0], b[1] + off]], ink, r < 2 ? 0.8 : 1.1);
    }
  }
  return nodes.map((l, i) => [l, at(i), r]);
}
export function drawGroups(c, state) {
  const { frame, theme, hues, keep, w } = state;
  const on = arranged(state);
  const small = w < 520;
  const mine = new Map(); // the forces of this universe, by the group they have
  for (const f of frame.forces) mine.set(f.kind, [...(mine.get(f.kind) ?? []), f]);
  c.font = `${small ? 11 : 12}px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "left";
  c.fillText(small ? "Charges that one particle can have at once:" : "How many charges of one force a particle can have at once", on.x, on.top + 11);
  for (let k = 0; k < RANKS && on.tall > 26; k++) {
    c.textAlign = "center";
    c.fillText(String(k + 1), on.x + on.names + (k + 0.5) * on.cell, on.from - 5);
  }
  const line = (r) => on.from + r * on.tall;
  // What the marks mean, in the room beside U(1).
  if (on.tall > 34 && on.cell > 34) {
    const [lx, ly] = [on.x + on.names + 1.25 * on.cell, line(0) + on.tall / 2 - (small ? 8 : 10)];
    const words = [["ring", "a long root"], ["dot", "a short one"], ["half", "tells matter from its mirror image"]];
    let px = lx;
    words.forEach(([mark, text], k) => {
      const [mx, my] = small ? [lx, ly - 6 + k * 14] : [px, ly + 8];
      sign(c, mark, mx, my, theme);
      c.font = `${small ? 11 : 12}px ${SANS}`;
      c.textAlign = "left";
      c.fillStyle = theme.soft;
      c.fillText(text, mx + 9, my + 4);
      px += 30 + 6.6 * text.length;
    });
  }
  ["One charge", ...ROWS.map((r) => r.words)].forEach((words, r) => {
    if (r) polyline(c, [[on.x, line(r)], [on.x + on.wide, line(r)]], theme.line, 1);
    if (!small) {
      c.textAlign = "left";
      c.font = `13px ${SANS}`;
      c.fillStyle = theme.ink;
      c.fillText(words, on.x, line(r) + on.tall / 2 + 4);
    }
    if (r > 0 && r < 5) { // they never end
      c.textAlign = "center";
      c.font = `${small ? 14 : 18}px ${SERIF}`;
      c.fillStyle = theme.ink;
      c.fillText("…", on.x + on.wide - on.more / 2, line(r) + on.tall / 2 + 3);
    }
  });
  for (const { name, box: [x, y, a, b] } of on.cells) {
    const it = about(name);
    const own = !it.same && mine.get(name);
    const lit = frame.group === name;
    if (lit || keep.group === name) { c.fillStyle = theme.well; c.fillRect(x + 1, y + 1, a - 2, b - 2); }
    if (lit) { c.strokeStyle = theme.strong; c.lineWidth = 1.6; c.strokeRect(x + 1.5, y + 1.5, a - 3, b - 3); }
    const ink = it.same ? theme.soft : theme.ink;
    const size = min(a / 4.1, small ? 13 : 16);
    c.textAlign = "center";
    c.font = `${own ? "600 " : ""}${size}px ${SERIF}`;
    c.fillStyle = own ? hues?.force(own[0].name) ?? theme.strong : ink;
    c.fillText(name.replace(/^([GFE])(\d)$/u, (_, l, d) => l + "₀₁₂₃₄₅₆₇₈"[d]), x + a / 2, y + (b > 31 ? min(b * 0.34, 22) : b / 2 + 5));
    if (own && b > 30) polyline(c, [[x + a * 0.2, y + min(b * 0.34, 22) + 4], [x + a * 0.8, y + min(b * 0.34, 22) + 4]], hues?.force(own[0].name) ?? theme.strong, 2);
    if (it.same) {
      c.font = `${min(a / 5.2, small ? 10 : 12)}px ${SANS}`;
      c.fillStyle = theme.soft;
      if (b > 30) c.fillText(`= ${it.same === "SU(2) twice" ? "2 SU(2)" : it.same}`, x + a / 2, y + b * 0.72);
      continue;
    }
    if (b > 40) for (const [long, [px, py], r] of diagram(c, it, [x + 2, y + b * 0.4, a - 4, b * 0.3], theme.soft) ?? []) disc(c, px, py, r, long ? theme.paper : theme.ink, theme.ink, r < 2 ? 0.9 : 1.2);
    c.font = `${min(a / 5, 11.5)}px ${SANS}`;
    c.fillStyle = theme.soft;
    c.textAlign = "center";
    if (b > 52 || (b < 40 && b > 31)) {
      const text = a > 62 ? `${it.bosons} boson${it.bosons === 1 ? "" : "s"}` : String(it.bosons);
      c.fillText(text, x + a / 2, y + b - 6);
      if (it.chiral && name !== "U(1)" && b > 52) sign(c, "half", x + a / 2 + (a > 62 ? 3 * text.length + 9 : 14), y + b - 10, theme);
    }
  }
  if (!on.strip) return;
  const [sx, sy, sw, sh] = on.strip;
  c.textAlign = "left";
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  const forces = [...frame.forces].map((f) => `${f.short} ${f.kind}`).join(", ");
  const it = frame.group && about(frame.group);
  const text = it ? (it.same ? `${it.name} is ${it.same}` : `${it.name}: ${it.bosons} boson${it.bosons === 1 ? "" : "s"}, smallest matter with ${it.smallest} state${it.smallest === 1 ? "" : "s"}`) : small ? `Underlined: ${[...frame.forces].map((f) => f.kind).join(", ")} of this universe` : `Underlined are those of this universe: ${forces}`;
  c.fillText(cut(c, text, on.button ? sw - 150 : sw), sx, sy + sh / 2 + 5);
  if (on.button) {
    const [bx, by, bw, bh] = on.button;
    c.fillStyle = keep.group === "add" ? theme.veil(0.2) : theme.veil(0.1);
    c.fillRect(bx, by, bw, bh);
    c.strokeStyle = theme.rule;
    c.lineWidth = 1;
    c.strokeRect(bx, by, bw, bh);
    c.textAlign = "center";
    c.fillStyle = theme.strong;
    c.fillText("Add such a force", bx + bw / 2, by + bh / 2 + 4.5);
  }
}
function cut(c, text, wide) {
  if (c.measureText(text).width <= wide) return text;
  const n = max(1, floor((text.length * wide) / c.measureText(text).width) - 1);
  return `${text.slice(0, n)}…`;
}
/** The marks of the key: a ring, a dot, and a disc that is half full. */
function sign(c, mark, x, y, theme) {
  if (mark !== "half") return void disc(c, x, y, 3.2, mark === "dot" ? theme.ink : theme.paper, theme.ink, 1.2);
  disc(c, x, y, 3.6, null, theme.soft, 1.1);
  c.beginPath();
  c.arc(x, y, 3.6, -Math.PI / 2, Math.PI / 2);
  c.closePath();
  c.fillStyle = theme.soft;
  c.fill();
}
/** How many different ones are shown. */
export const shown = () => ceil([...new Set(["U(1)", ...ROWS.flatMap((r) => r.cells)])].filter((name) => name && !SAME[name]).length);
