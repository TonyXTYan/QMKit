// A board on which Feynman diagrams are put together by hand: vertices with loose ends, what may join what and why not, and which diagram it is in the end. Nothing here draws.
//
// A board is plain data:
//   ports     the outer lines that are given, [{ id: "p0", code, out }]: in from the left, out to the right. None if everything is free
//   vertices  [{ id, kind, x, y }], each a vertex of standard-model.js. x and y go from 0 to 1, time to the right
//   joins     [[end, end], …], where an end is [vertex id, number of its line], or [port id, 0]
//   pins      { "v1:0": "m" }: a line that is to be this particle, where the vertex leaves a choice

import { FERMIONS, anti, charges, kindOf, nameOf, vertexOf } from "./standard-model.js";
import { reactionOf } from "./feynman.js";

const key = ([id, i]) => `${id}:${i}`;
export const EMPTY = Object.freeze({ ports: [], vertices: [], joins: [], pins: {} });

/** The reactions to find all diagrams of, from easy to hard: a name for settings and links, what goes in, what comes out, and the energy that its number is told at, GeV. */
export const GOALS = Object.freeze([
  ["top", ["t"], ["b", "W+"]], ["muon", ["m"], ["vm", "e", "ve~"]], ["muons", ["e", "e~"], ["m", "m~"], 91.1879], ["compton", ["e", "A"], ["e", "A"], 0.001],
  ["photons", ["e", "e~"], ["A", "A"], 10], ["neutrino", ["ve", "e"], ["ve", "e"], 1], ["higgs", ["e", "e~"], ["Z", "H"], 250], ["pairs", ["e", "e~"], ["W-", "W+"], 200],
  ["creation", ["A", "A"], ["e", "e~"], 10], ["emu", ["e", "m"], ["e", "m"], 1], ["drellyan", ["u", "u~"], ["m", "m~"], 40], ["moller", ["e", "e"], ["e", "e"], 1],
  ["gluons", ["u", "u~"], ["g", "g"], 500], ["bhabha", ["e", "e~"], ["e", "e~"], 91.1879], ["bosons", ["W+", "W-"], ["Z", "Z"], 1000], ["glue", ["g", "g"], ["g", "g"], 500],
].map(([id, ins, outs, E = null]) => Object.freeze({ id, ins, outs, E })));
export const goalOf = (id) => GOALS.find((g) => g.id === id) ?? null;
/** An empty board with the outer lines of a goal. */
export const boardFor = (goal) => ({
  ...EMPTY, ports: goal ? [...goal.ins.map((code, i) => ({ id: `p${i}`, code, out: false })), ...goal.outs.map((code, i) => ({ id: `p${goal.ins.length + i}`, code, out: true }))] : [],
});

// --- which particle each line is ------------------------------------------------------------------------------------------------
/** All ways to fill the lines of a kind of vertex, the most familiar first, with those of its own that are alike in every order. */
const ORDER = ["e", "u", "ve", "d", "m", "vm", "s", "c", "b", "t", "l", "vt"];
const ways = new Map();
function waysOf(kind) {
  if (!ways.has(kind)) {
    const rank = (line) => Math.max(...line.filter((c) => kindOf(c).spin === 1 / 2).map((c) => ORDER.indexOf(kindOf(c).id)), 0);
    ways.set(kind, [...vertexOf(kind).lines].sort((a, b) => rank(a) - rank(b)));
  }
  return ways.get(kind);
}
/**
 * The particle on every line of a board, as what enters each vertex: { "v1": ["e", "e~", "A"], … }. Null if no choice fits all joins. A line that is not settled by what it
 * is joined to gets its pin, or else the most familiar particle that fits.
 */
export function solve(board) {
  const mates = new Map();
  for (const [a, b] of board.joins) mates.set(key(a), b).set(key(b), a);
  const port = Object.fromEntries(board.ports.map((p) => [p.id, p.out ? p.code : anti(p.code)])); // as if the port were a vertex that the line enters
  const got = {};
  const fits = (v, line) => line.every((code, i) => {
    const pin = board.pins[`${v.id}:${i}`];
    if (pin && pin !== code) return false;
    const mate = mates.get(`${v.id}:${i}`);
    if (!mate) return true;
    const [id, j] = mate;
    if (id in port) return anti(port[id]) === code;
    if (id === v.id) return anti(line[j]) === code;
    return !got[id] || anti(got[id][j]) === code;
  });
  // Those next to a port or to one that is done come first, so that a wrong choice shows at once.
  const left = [...board.vertices];
  const order = [];
  const settled = new Set(Object.keys(port));
  while (left.length) {
    const near = left.findIndex((v) => vertexOf(v.kind).legs.some((_, i) => settled.has(mates.get(`${v.id}:${i}`)?.[0]) || board.pins[`${v.id}:${i}`]));
    const [v] = left.splice(Math.max(near, 0), 1);
    settled.add(v.id);
    order.push(v);
  }
  const next = (n) => {
    if (n === order.length) return true;
    const v = order[n];
    for (const line of waysOf(v.kind)) {
      if (!fits(v, line)) continue;
      got[v.id] = line;
      if (next(n + 1)) return true;
      delete got[v.id];
    }
    return false;
  };
  return next(0) ? got : null;
}
/** Every end that nothing is joined to, ports first: [id, i]. */
export function loose(board) {
  const used = new Set(board.joins.flat().map(key));
  return [...board.ports.map((p) => [p.id, 0]), ...board.vertices.flatMap((v) => vertexOf(v.kind).legs.map((_, i) => [v.id, i]))].filter((e) => !used.has(key(e)));
}

// --- joining --------------------------------------------------------------------------------------------------------------------
const legOf = (board, [id, i]) => {
  const p = board.ports.find((it) => it.id === id);
  return p ? { code: p.out ? p.code : anti(p.code), port: p } : { leg: vertexOf(board.vertices.find((v) => v.id === id).kind).legs[i] };
};
const LINE = { A: "a photon", Z: "a Z", g: "a gluon", H: "a Higgs", W: "a W", "W+": "a W", "W-": "a W" };
/** What an end is, in a word or two. */
const called = ({ code, leg }) => LINE[code ?? leg] ?? (code ? nameOf(kindOf(code).id) : "a fermion");
const isFermion = ({ code, leg }) => (code ? kindOf(code).spin === 1 / 2 : leg === "in" || leg === "out");
/** Which way a fermion's arrow runs at an end, seen from its own vertex. */
const enters = ({ code, leg }) => (code ? !code.endsWith("~") : leg === "in");

/** The board with two ends joined, or { why } in a sentence a visitor can use. */
export function join(board, a, b) {
  const [A, B] = [legOf(board, a), legOf(board, b)];
  if (A.port && B.port) return { why: "These two would pass each other by. Put a vertex between them." };
  if (a[0] === b[0]) return { why: "A line does not go back to where it came from. Such a loop only shifts masses, and this board leaves it out." };
  const taken = (end) => board.joins.some(([x, y]) => (x[0] === end[0] && x[1] === end[1]) || (y[0] === end[0] && y[1] === end[1]));
  if (taken(a) || taken(b)) return { why: "That end is already joined. A line has only two ends." };
  const next = { ...board, joins: [...board.joins, [a, b]] };
  if (solve(next)) return { board: next };
  const loosePins = { ...next, pins: {} };
  if (Object.keys(board.pins).length && solve(loosePins)) return { board: loosePins };
  return { why: reason(board, a, b, A, B) };
}
function reason(board, a, b, A, B) {
  if (isFermion(A) !== isFermion(B)) return `A line is one particle from end to end. It cannot start as ${called(A)} and end as ${called(B)}.`;
  if (!isFermion(A)) return `A line is one particle from end to end. It cannot start as ${called(A)} and end as ${called(B)}.`;
  if (enters(A) === enters(B)) return "The arrows would run against each other. A fermion's arrow goes on in one direction, through every vertex.";
  // Two fermion ends that fit in kind: then the vertex does not take what comes along the line.
  const got = solve(board);
  const at = (end, it) => it.code ?? got?.[end[0]]?.[end[1]];
  for (const [x, X, y] of [[a, A, b], [b, B, a]]) {
    const v = board.vertices.find((it) => it.id === y[0]);
    if (!v) continue;
    const comes = kindOf(X.code ?? at(x, X) ?? "e");
    const name = nameOf(comes.id);
    if (v.kind === "ffA" && comes.Q === 0) return `${name} has no electric charge, so a photon does not meet it.`;
    if (v.kind === "ffg" && comes.colours === 1) return `${name} has no colour, so a gluon does not meet it.`;
    if (v.kind === "ffH" && comes.mass === 0) return `${name} has no mass here, so the Higgs does not meet it.`;
  }
  const [p, q] = [at(a, A), at(b, B)];
  if (p && q && kindOf(p).id !== kindOf(q).id) return `That line would be ${nameOf(kindOf(p).id)} at one end and ${nameOf(kindOf(q).id)} at the other. Only a W changes one into another.`;
  return "No choice of particles makes every vertex on this line one that exists.";
}

const far = (a, b, size) => Math.hypot((a.x - b.x) * size[0], (a.y - b.y) * size[1]);
/** Where a port stands: its lines come in at x = 0 and leave at x = 1. */
export function portAt(board, id) {
  const p = board.ports.find((it) => it.id === id);
  const mine = board.ports.filter((it) => it.out === p.out);
  const i = mine.indexOf(p);
  const y = mine.length === 1 ? 0.5 : mine.length === 2 ? [0.2, 0.8][i] : 0.12 + (0.76 * i) / (mine.length - 1);
  return { x: p.out ? 1 : 0, y };
}
const placeOf = (board, id) => board.vertices.find((v) => v.id === id) ?? portAt(board, id);

/** Whether what hangs together with a vertex has no loose end left while others still wait. */
function shutOff(board, id) {
  const open = loose(board);
  if (!open.length) return false;
  const seen = new Set([id]);
  for (let grew = true; grew;) {
    grew = false;
    for (const [a, b] of board.joins) {
      if (seen.has(a[0]) === seen.has(b[0])) continue;
      seen.add(a[0]).add(b[0]);
      grew = true;
    }
  }
  return !open.some(([x]) => seen.has(x));
}
/**
 * What a vertex joins by itself where it stands: as many loose ends within reach as fit, and of those the nearest. It never shuts itself off from outer lines that still
 * wait. If nothing fits, `why` says what is wrong with the nearest end. `size` is that of the board in points.
 */
export function reachOut(board, id, size, reach = 0.62) {
  const me = board.vertices.find((v) => v.id === id);
  const kind = vertexOf(me.kind).legs;
  const ends = loose(board).filter(([other]) => other !== id)
    .map((end) => ({ end, d: far(placeOf(board, end[0]), me, size) }))
    .filter(({ d }) => d < reach * size[0])
    .sort((p, q) => p.d - q.d).slice(0, 8);
  let best = { board, n: 0, d: 0 };
  const go = (now, k, n, d) => {
    if ((n > best.n || (n === best.n && n && d < best.d)) && !shutOff(now, id)) best = { board: now, n, d };
    if (k === ends.length || n + (ends.length - k) < best.n) return;
    const { end, d: more } = ends[k];
    const mine = loose(now).filter(([x]) => x === id);
    const tried = new Set();
    // No second line between the same two by itself: that is a loop, and somebody has to want it.
    if (!now.joins.some((j) => j.some(([x]) => x === id) && j.some(([x]) => x === end[0]))) {
      for (const leg of mine) {
        if (tried.has(kind[leg[1]])) continue;
        tried.add(kind[leg[1]]);
        const out = join(now, end, leg);
        if (out.board) go(out.board, k + 1, n + 1, d + more);
      }
    }
    go(now, k + 1, n, d);
  };
  go(board, 0, 0, 0);
  let why = null;
  if (!best.n && ends.length && ends[0].d < 0.25 * size[0]) {
    const all = loose(board).filter(([x]) => x === id).map((leg) => join(board, ends[0].end, leg));
    if (!all.some((o) => o.board)) why = (all.find((o) => /arrow/.test(o.why) === false && /start as/.test(o.why) === false) ?? all[0])?.why ?? null;
  }
  return { board: best.board, joined: best.n, why };
}

export const without = (board, id) => ({
  ...board, vertices: board.vertices.filter((v) => v.id !== id), joins: board.joins.filter((j) => !j.some(([x]) => x === id)),
  pins: Object.fromEntries(Object.entries(board.pins).filter(([k]) => !k.startsWith(`${id}:`))),
});
export const cut = (board, n) => ({ ...board, joins: board.joins.filter((_, i) => i !== n) });
export const moved = (board, id, x, y) => ({ ...board, vertices: board.vertices.map((v) => (v.id === id ? { ...v, x, y } : v)) });
/** The next particle that a loose line of a free board could be. */
export function turn(board, end) {
  const now = solve(board)?.[end[0]]?.[end[1]];
  const { leg } = legOf(board, end);
  if (!now || (leg !== "in" && leg !== "out")) return board;
  const names = ORDER.filter((f) => FERMIONS.includes(f));
  const s = now.endsWith("~") ? "~" : "";
  const from = names.indexOf(kindOf(now).id);
  const rest = Object.fromEntries(Object.entries(board.pins).filter(([id]) => id !== key(end)));
  for (const kept of [rest, {}]) { // what was settled before stays, unless nothing else is left
    for (let k = 1; k < names.length; k++) {
      const pins = { ...kept, [key(end)]: names[(from + k) % names.length] + s };
      if (solve({ ...board, pins })) return { ...board, pins };
    }
  }
  return board;
}

// --- what it is in the end ------------------------------------------------------------------------------------------------------
/** The pieces that hang together, as sets of vertex ids, and the loops: lines − vertices + pieces. */
export function counts(board) {
  const parent = Object.fromEntries(board.vertices.map((v) => [v.id, v.id]));
  const find = (id) => (parent[id] === id ? id : (parent[id] = find(parent[id])));
  const inner = board.joins.filter(([a, b]) => a[0] in parent && b[0] in parent);
  for (const [a, b] of inner) parent[find(a[0])] = find(b[0]);
  const pieces = new Set(board.vertices.map((v) => find(v.id))).size;
  return { vertices: board.vertices.length, inner: inner.length, pieces, loops: inner.length - board.vertices.length + pieces };
}
/**
 * The reaction that a board shows and which of its diagrams this is: { ins, outs, reaction, index, complete, why }. A board with only its left side given takes what is loose as going out. On a free board the loose lines that point left come in
 * and the others go out; `side(end)` says which. `index` is null for a loop.
 */
export function read(board, side = () => "out") {
  const got = solve(board);
  const n = counts(board);
  const open = loose(board);
  const none = { reaction: null, index: null, complete: false, ...n };
  if (!got || !board.vertices.length) return none;
  if (n.pieces > 1) return { ...none, why: "pieces" };
  let outer;
  if (board.ports.length) {
    if (open.length && (board.ports.some((p) => p.out) || open.some(([id]) => board.ports.some((p) => p.id === id)))) return none;
    outer = board.ports.map((p) => ({ code: p.code, out: p.out, end: board.joins.flatMap(([a, b]) => (a[0] === p.id ? [b] : b[0] === p.id ? [a] : []))[0] }));
    outer.push(...open.map((end) => ({ code: anti(got[end[0]][end[1]]), out: true, end }))); // with nothing given on the right, what is loose goes out
  } else {
    outer = open.map((end) => {
      const out = side(end) === "out";
      const code = got[end[0]][end[1]];
      return { code: out ? anti(code) : code, out, end };
    });
    outer = [...outer.filter((o) => !o.out), ...outer.filter((o) => o.out)];
  }
  const [ins, outs] = [false, true].map((side) => outer.filter((o) => o.out === side).map((o) => o.code));
  const it = { ...none, complete: true, ins, outs };
  if (!ins.length || !outs.length) return { ...it, why: "nothing" };
  if (n.loops) return { ...it, why: "loop" };
  if (ins.length > 2 || ins.length + outs.length > 5) return { ...it, why: "many" };
  const text = textOf(board, got, outer);
  const reaction = reactionOf(ins, outs);
  const index = reaction.diagrams.findIndex((d) => d.text === text);
  return { ...it, reaction, index: index < 0 ? null : index };
}
/** A tree written out from its last outer line, in the way of Node.text in feynman.js. */
function textOf(board, got, outer) {
  const mate = new Map();
  for (const [a, b] of board.joins) mate.set(key(a), b).set(key(b), a);
  const number = new Map(outer.map((o, i) => [key(o.end), i]));
  const from = ([id, i]) => { // all that is behind a vertex, seen from its line i
    const line = got[id];
    const parts = line.map((_, j) => j).filter((j) => j !== i).map((j) => {
      const k = `${id}:${j}`;
      return number.has(k) ? String(number.get(k)) : from(mate.get(k));
    });
    return `${anti(line[i])}(${parts.sort().join(",")})`;
  };
  return from(outer.at(-1).end);
}

// --- a diagram laid out ---------------------------------------------------------------------------------------------------------
/** A board that shows one of the diagrams that feynman.js found, with its vertices in order from left to right. */
export function laidOut(reaction, index) {
  const { ins, outs, diagrams } = reaction;
  const { terms: [root], channel } = diagrams[index];
  const ports = boardFor({ ins, outs }).ports;
  const vertices = [];
  const joins = [];
  const last = ins.length + outs.length - 1;
  const add = (node) => { // returns the end by which it leaves
    const id = `v${vertices.length + 1}`;
    vertices.push({ id, kind: node.vertex });
    const codes = [...node.parts.map((p) => p.code), anti(node.code)];
    const line = vertexOf(node.vertex).lines.find((l) => [...l].sort().join() === [...codes].sort().join());
    const free = line.map((code, i) => [code, i]);
    const take = (code) => free.splice(free.findIndex(([c]) => c === code), 1)[0][1];
    for (const part of node.parts) {
      const mine = [id, take(part.code)];
      joins.push([part.vertex ? add(part) : [`p${Math.log2(part.set)}`, 0], mine]);
    }
    return [id, take(anti(node.code))];
  };
  joins.push([add(root), [`p${last}`, 0]]);
  const board = { ports, vertices, joins, pins: {} };
  const at = (id) => vertices.find((v) => v.id === id);
  const near = (id) => joins.filter((j) => j.some(([x]) => x === id)).map((j) => j.find(([x]) => x !== id)[0]);
  if (vertices.length === 1) Object.assign(vertices[0], { x: ins.length === 1 ? 0.45 : 0.5, y: 0.5 });
  else if (vertices.length === 2 && channel !== "decay") {
    const first = vertices.find((v) => near(v.id).includes("p0"));
    const other = vertices.find((v) => v !== first);
    if (channel === "s") Object.assign(first, { x: 0.3, y: 0.5 }), Object.assign(other, { x: 0.7, y: 0.5 });
    else Object.assign(first, { x: channel === "t" ? 0.5 : 0.4, y: 0.24 }), Object.assign(other, { x: channel === "t" ? 0.5 : 0.4, y: 0.76 });
  } else {
    // Each in the middle of its neighbours, with what comes in pulling twice as hard.
    for (const v of vertices) Object.assign(v, { x: 0.5, y: 0.5 });
    for (let k = 0; k < 200; k++) {
      for (const v of vertices) {
        let [x, y, w] = [0, 0, 0];
        for (const id of near(v.id)) {
          const p = at(id) ?? portAt(board, id);
          const pull = !at(id) && p.x === 0 ? 2 : 1;
          [x, y, w] = [x + pull * p.x, y + pull * p.y, w + pull];
        }
        Object.assign(v, { x: x / w, y: y / w });
      }
    }
  }
  return board;
}
/** What a vertex's lines carry, added up, for showing: the sums are all 0. */
export const sums = (line) => line.map((code) => ({ code, ...charges(code) }));
