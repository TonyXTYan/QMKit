// What a board of feynman-sandbox.js says as an equation, piece by piece, also while it is not finished: one factor for each vertex and each line. And the Lagrangian of the
// Standard Model as a list of terms, with those that a board uses. Nothing here draws and no number is worked out.
//
// The rules are those of standard-model.js: metric (+ − − −), every momentum at a vertex runs into it, unitary gauge for W and Z, Feynman's gauge for light and gluons.
// tests/symbolic/standard-model-equations.py reads these very words and works them out, and gets the amplitudes of feynman.js.

import { VERTICES, anti, kindOf, vertexOf } from "./standard-model.js";
import { counts, loose, read, solve } from "./feynman-sandbox.js";
import { reactionOf } from "./feynman.js";

const key = ([id, i]) => `${id}:${i}`;
const small = (n) => [...String(n)].map((d) => "₀₁₂₃₄₅₆₇₈₉"[d]).join("");
const isMatter = (code) => kindOf(code).spin === 1 / 2;
const isVector = (code) => kindOf(code).spin === 1;

// --- the Lagrangian -------------------------------------------------------------------------------------------------------------
/** What each kind of particle has by itself, which says how it travels. For light and gluons the last part is the choice of gauge. */
const FREE = [
  { id: "A", term: "−¼ (∂_μ A_ν − ∂_ν A_μ)² − ½ (∂^μ A_μ)²" }, { id: "g", term: "−¼ (∂_μ G^a_ν − ∂_ν G^a_μ)² − ½ (∂^μ G^a_μ)²" }, { id: "f", term: "ψ̄ (i γ^μ ∂_μ − m) ψ" },
  { id: "W", term: "−½ W⁺_μν W⁻^μν + m_W² W⁺_μ W⁻^μ" }, { id: "Z", term: "−¼ Z_μν Z^μν + ½ m_Z² Z_μ Z^μ" }, { id: "H", term: "½ (∂_μ H)² − ½ m_H² H²" },
];
/** The whole Lagrangian after the Higgs field has settled: what travels, and then what meets. Each has an id, that of a particle ("f" for all matter) or of a vertex. */
export const LAGRANGIAN = Object.freeze([...FREE, ...VERTICES].map(({ id, term }) => Object.freeze({ id, term, free: FREE.some((f) => f.id === id) })));
/** The free term that a line has. */
export const freeOf = (code) => (isMatter(code) ? "f" : kindOf(code).id);
/** The terms that a board needs, and which kinds of matter are on it. */
export function termsOf(board) {
  const got = solve(board) ?? {};
  const codes = [...board.ports.map((p) => p.code), ...Object.values(got).flat()];
  return { terms: [...new Set([...codes.map(freeOf), ...board.vertices.map((v) => v.kind)])], matter: [...new Set(codes.filter(isMatter).map((c) => kindOf(c).id))] };
}

// --- momenta --------------------------------------------------------------------------------------------------------------------
/** A sum of momenta in words, with what counts plus first. */
function sumOf(vec) {
  const all = [...vec].filter(([, n]) => n).sort((a, b) => Math.sign(b[1]) - Math.sign(a[1]));
  return all.map(([name, n], i) => `${n < 0 ? (i ? " − " : "−") : i ? " + " : ""}${name}`).join("") || "0";
}
const negative = (vec) => new Map([...vec].map(([k, n]) => [k, -n]));
const simpler = (a, b) => { // the shorter way to write the same momentum
  const cost = (v) => [...v].reduce((s, [name, n]) => s + (n > 0 ? 1 : n < 0 ? 1.4 : 0) + (n ? 1e-3 * (name.charCodeAt(1) || 0) / 8330 : 0), 0); // of two alike, that with the first momenta
  return cost(b) < cost(a) - 1e-9 ? b : a;
};
/**
 * What runs along every inner line: { from, to, name, vec }, from one end to the other, along the arrow for matter. `vec` says how much of each outer momentum and each loop
 * momentum, or is null while a loose end leaves it open. One line of every loop has a momentum of its own, ℓ.
 */
function flows(board, got, outer, open) {
  const ids = new Set(board.vertices.map((v) => v.id));
  const inner = board.joins.map((j, n) => ({ n, j })).filter(({ j }) => j.every(([id]) => ids.has(id))).map(({ n, j: [a, b] }) => {
    const code = got[b[0]][b[1]]; // enters at b
    return code.endsWith("~") ? { n, from: b, to: a, code: anti(code) } : { n, from: a, to: b, code };
  });
  const group = Object.fromEntries([...ids].map((id) => [id, id]));
  const find = (id) => (group[id] === id ? id : find(group[id]));
  for (const l of inner) {
    const [a, b] = [find(l.from[0]), find(l.to[0])];
    l.loop = a === b;
    if (!l.loop) group[a] = b;
  }
  const loops = inner.filter((l) => l.loop);
  const plain = inner.filter((l) => !l.loop);
  loops.forEach((l, i) => Object.assign(l, { name: loops.length > 1 ? `ℓ${small(i + 1)}` : "ℓ" }));
  plain.forEach((l, i) => Object.assign(l, { name: plain.length > 1 ? `q${small(i + 1)}` : "q" }));
  for (const l of loops) l.vec = new Map([[l.name, 1]]);
  for (const l of plain) {
    const side = (start) => { // all that hangs on one side of the line, over lines that close no loop
      const seen = new Set([start]);
      for (let grew = true; grew;) {
        grew = false;
        for (const o of plain) {
          if (o === l || seen.has(o.from[0]) === seen.has(o.to[0])) continue;
          seen.add(o.from[0]).add(o.to[0]);
          grew = true;
        }
      }
      return seen;
    };
    const into = (seen) => { // what enters there from everywhere else, or null
      if (open.some(([id]) => seen.has(id))) return null;
      const vec = new Map();
      const add = (name, n) => vec.set(name, (vec.get(name) ?? 0) + n);
      for (const o of outer) if (o.end && seen.has(o.end[0])) add(o.name, o.out ? -1 : 1);
      for (const o of loops) {
        if (seen.has(o.to[0])) add(o.name, 1);
        if (seen.has(o.from[0])) add(o.name, -1);
      }
      return vec;
    };
    const [behind, ahead] = [side(l.from[0]), side(l.to[0])];
    const [a, b] = [into(behind), into(ahead)];
    l.vec = a && b ? simpler(a, negative(b)) : a ?? (b && negative(b));
    // A sum of what comes in, or of what goes out, is that of something that could be real.
    const outs = [behind, ahead].map((s) => outer.filter((o) => o.end && s.has(o.end[0])).map((o) => o.out));
    l.real = Boolean(l.vec) && !loops.length && outs.some((s) => s.length > 1 && s.every((v) => v === s[0]));
    // A line without an arrow may be read either way, so it runs with what comes in first.
    if (!isMatter(l.code) && l.vec && [...l.vec].find(([, n]) => n)?.[1] < 0) Object.assign(l, { from: l.to, to: l.from, code: anti(l.code), vec: negative(l.vec) });
  }
  return inner;
}

/** In how many ways the inner lines of a diagram can change places without changing it. */
function symmetry(board, got) {
  const mate = new Map();
  for (const [a, b] of board.joins) mate.set(key(a), b).set(key(b), a);
  const kind = Object.fromEntries(board.vertices.map((v) => [v.id, v.kind]));
  const start = board.vertices.find((v) => got[v.id].some((_, i) => !(mate.get(`${v.id}:${i}`)?.[0] in kind)));
  if (!start) return 1;
  // An outer line stays where it is. From there on, follow every line and count the choices that fit.
  const go = (map, todo) => { // map: end → end
    if (!todo.length) return 1;
    const [[id, i], ...rest] = todo;
    const there = map.get(`${id}:${i}`);
    const [a, b] = [mate.get(`${id}:${i}`), mate.get(key(there))];
    if (!(a?.[0] in kind) || !(b?.[0] in kind)) return a?.[0] === b?.[0] && (a || key(there) === `${id}:${i}`) ? go(map, rest) : 0;
    if (map.has(key(a))) return key(map.get(key(a))) === key(b) ? go(map, rest) : 0;
    if (kind[a[0]] !== kind[b[0]] || got[a[0]][a[1]] !== got[b[0]][b[1]]) return 0;
    return spread(map, rest, a, b);
  };
  const spread = (map, todo, a, b) => { // vertex a[0] goes to b[0], its line a[1] to b[1]: every way for the other lines
    const mine = got[a[0]].map((_, i) => i).filter((i) => i !== a[1]);
    let n = 0;
    const deal = (k, used, now) => {
      if (k === mine.length) {
        n += go(now, [...todo, ...got[a[0]].map((_, i) => [a[0], i])]);
        return;
      }
      got[b[0]].forEach((code, j) => {
        if (used.has(j) || code !== got[a[0]][mine[k]]) return;
        deal(k + 1, new Set([...used, j]), new Map(now).set(`${a[0]}:${mine[k]}`, [b[0], j]));
      });
    };
    deal(0, new Set([b[1]]), new Map(map).set(key(a), b));
    return n;
  };
  const first = got[start.id].findIndex((_, i) => !(mate.get(`${start.id}:${i}`)?.[0] in kind));
  return spread(new Map(), [], [start.id, first], [start.id, first]);
}

// --- factors --------------------------------------------------------------------------------------------------------------------
const THIRDS = { 1: "⅓ ", 2: "⅔ ", 3: "" };
const massOf = (code) => ({ e: "m_e", m: "m_μ", l: "m_τ" }[kindOf(code).id] ?? `m_${kindOf(code).id}`);
/** The rule of a vertex with matter, for this matter. `into` is what comes along the arrow and `out` what leaves. */
function matterRule(kind, into, out, index, colour) {
  const f = kindOf(into);
  const q = THIRDS[Math.round(3 * Math.abs(f.Q))];
  if (kind === "ffA") return `${f.Q > 0 ? "−" : ""}${q}i e γ^${index}`;
  if (kind === "ffg") return `i g_s γ^${index} T^${colour}`;
  if (kind === "ffH") return `−i ${massOf(into)}/v`;
  if (kind === "ffZ") return f.Q ? `−i (g/cos θ) γ^${index} (${f.T3 > 0 ? "" : "−"}½ P_L ${f.Q > 0 ? "−" : "+"} ${q}sin²θ)` : `−½ i (g/cos θ) γ^${index} P_L`;
  const [u, d] = f.T3 > 0 ? [f, kindOf(out)] : [kindOf(out), f];
  return `−i (g/√2) ${f.kind === "quark" ? `V${f.T3 > 0 ? "*" : ""}_${u.id}${d.id} ` : ""}γ^${index} P_L`;
}
/** The rule of a vertex without matter, with the index and the entering momentum of each of its lines. */
function bosonRule(kind, x, p, a, spare) {
  const [i, j, k, l] = x;
  const four = `(2 g^${i}${j} g^${k}${l} − g^${i}${k} g^${j}${l} − g^${i}${l} g^${j}${k})`;
  switch (kind) {
    case "WWA": return [`i e Γ^${i}${j}${k}(${p})`];
    case "WWZ": return [`i g cos θ Γ^${i}${j}${k}(${p})`];
    case "ggg": return [`g_s f^${a.join("")} Γ^${i}${j}${k}(${p})`];
    case "WWH": case "WWHH": case "ZZH": case "ZZHH": return [`2 i (m_${kind[0]}²/v${kind.length > 3 ? "²" : ""}) g^${i}${j}`];
    case "HHH": case "HHHH": return [`−3 i m_H²/v${kind.length > 3 ? "²" : ""}`];
    case "WWWW": return [`i g² ${four}`];
    case "WWZZ": return [`−i g² cos²θ ${four}`];
    case "WWAA": return [`−i e² ${four}`];
    case "WWAZ": return [`−i e g cos θ ${four}`];
    default: { // four gluons, on three lines
      const [b, c, d, e] = a;
      return [
        `−i g_s² [f^${b}${c}${spare} f^${d}${e}${spare} (g^${i}${k} g^${j}${l} − g^${i}${l} g^${j}${k})`, `+ f^${b}${d}${spare} f^${c}${e}${spare} (g^${i}${j} g^${k}${l} − g^${i}${l} g^${j}${k})`,
        `+ f^${b}${e}${spare} f^${c}${d}${spare} (g^${i}${j} g^${k}${l} − g^${i}${k} g^${j}${l})]`,
      ];
    }
  }
}
/** The propagator of an inner line, as what stands above and below the stroke. */
function carried(l, ends, wide) {
  const { name: q, code } = l;
  const it = kindOf(code);
  const low = it.mass ? `${q}² − ${massOf(code)}²${wide && l.real && it.width ? ` + i ${massOf(code)} Γ_${it.id}` : ""}` : `${q}²`;
  if (isMatter(code)) return { top: it.mass ? `i (γ·${q} + ${massOf(code)})` : `i γ·${q}`, low };
  if (it.kind === "higgs") return { top: "i", low };
  const [a, b] = ends;
  return { top: it.mass ? `−i (g_${a}${b} − ${q}_${a} ${q}_${b}/${massOf(code)}²)` : `−i g_${a}${b}`, low };
}

const INDICES = [..."μνρσαβκλξηζχωφ"];
const COLOURS = [..."abcdhklnrstwxyz"]; // without e, f, g, i, j, m, o, p, q, u and v, which mean something else here
/**
 * The equation that a board stands for: { pieces, where, momenta, done, n, of, loops, why }.
 *   pieces   its factors in order, each { text } or { top, low } for a fraction, `pre` for a sign in front, and `of`, what on the board it is of: { vertex }, { line } or
 *            { end }. `wait` marks the factor of an outer line that is not joined to anything yet
 *   where    what the momenta inside are, as ["q = p₁ + p₂", …]
 *   momenta  names to write beside lines: { lines: { 0: "p₁", 4: "q" }, ends: { "v1:2": "p₃" } }
 *   done     whether it is a whole diagram. `n` of `of` is then its number among those without loops, or null
 * `side(end)` says of the loose lines of a board without ports which come in, as for `read`. Null if nothing fits the lines.
 */
export function equationOf(board, side = () => "out") {
  const got = solve(board);
  if (!got) return null;
  const is = read(board, side);
  const n = counts(board);
  const kind = Object.fromEntries(board.vertices.map((v) => [v.id, v.kind]));
  const mate = new Map();
  board.joins.forEach(([a, b], i) => mate.set(key(a), { end: b, line: i }).set(key(b), { end: a, line: i }));
  // The outer lines, numbered as in `read`
  let outer;
  let open = [];
  if (board.ports.length) {
    outer = board.ports.map((p) => ({ code: p.code, out: p.out, end: mate.get(`${p.id}:0`)?.end ?? null, line: mate.get(`${p.id}:0`)?.line, port: [p.id, 0] }));
    open = loose(board).filter(([id]) => id in kind);
  } else {
    const all = loose(board).map((end) => ({ out: side(end) === "out", end, code: got[end[0]][end[1]] })).map((o) => ({ ...o, code: o.out ? anti(o.code) : o.code }));
    outer = [...all.filter((o) => !o.out), ...all.filter((o) => o.out)];
  }
  outer.forEach((o, i) => (o.name = `p${small(i + 1)}`));
  const at = new Map(outer.filter((o) => o.end).map((o) => [key(o.end), o]));
  const inner = flows(board, got, outer, open);
  const lineAt = new Map(inner.flatMap((l) => [[key(l.from), l], [key(l.to), l]]));
  const done = is.complete && n.pieces === 1 && is.why !== "nothing";
  // An index for each end of a line of spin 1, a colour for each gluon
  const used = [0, 0];
  const next = (which) => { // the letters in turn, and then again with a stroke, and with two
    const list = [INDICES, COLOURS][which];
    const i = used[which]++;
    return list[i % list.length] + "′".repeat(Math.floor(i / list.length));
  };
  const [index, colour] = [new Map(), new Map()];
  const indexAt = (end) => index.get(key(end)) ?? (index.set(key(end), next(0)), index.get(key(end)));
  const colourAt = (end) => {
    const l = lineAt.get(key(end));
    const name = l ? key(l.from) : key(end);
    return colour.get(name) ?? (colour.set(name, next(1)), colour.get(name));
  };
  const enters = (end) => { // the momentum that enters by this line
    const o = at.get(key(end));
    if (o) return `${o.out ? "−" : ""}${o.name}`;
    const l = lineAt.get(key(end));
    return l ? `${key(l.from) === key(end) ? "−" : ""}${l.name}` : "·";
  };
  const wide = !outer.some((o) => ["W", "Z"].includes(kindOf(o.code).id)); // as `fitting` in feynman.js has it
  const pieces = [];
  const put = (it, of = null, more = {}) => pieces.push({ ...(typeof it === "string" ? { text: it } : it), of, ...more });
  const spinor = (o) => `${{ "false,true": "u", "false,false": "v̄", "true,true": "ū", "true,false": "v" }[[o.out, !o.code.endsWith("~")]]}(${o.name})`;
  const whose = (o) => (o.line === undefined ? { end: o.port ?? o.end } : { line: o.line });
  const drawn = new Set(); // vertices and lines that are written already
  const pairs = []; // outer numbers of matter, two for each chain: where its arrow ends and where it begins
  let closed = 0;
  const visit = (id) => {
    if (drawn.has(id)) return;
    let mine = [id];
    if (vertexOf(kind[id]).legs[0] === "in") mine = chain(id);
    else {
      drawn.add(id);
      const line = got[id];
      const all = line.map((_, i) => [id, i]);
      const x = all.map((e, i) => (isVector(line[i]) ? indexAt(e) : ""));
      const a = all.filter((_, i) => line[i] === "g").map(colourAt);
      const three = ["WWA", "WWZ", "ggg"].includes(kind[id]);
      bosonRule(kind[id], x, three ? all.map(enters).join(", ") : "", a, kind[id] === "gggg" ? next(1) : "").forEach((text) => put(text, { vertex: id }));
    }
    const ends = mine.flatMap((v) => got[v].map((code, i) => [code, [v, i]])).filter(([code]) => !isMatter(code));
    for (const [code, end] of ends) {
      const o = at.get(key(end));
      if (o && isVector(code)) put(`ε${o.out ? "*" : ""}${code === "g" ? `^${colourAt(end)}` : ""}_${indexAt(end)}(${o.name})`, whose(o));
    }
    for (const [code, end] of ends) {
      const l = lineAt.get(key(end));
      if (!l || drawn.has(l)) continue;
      drawn.add(l);
      const pair = key(l.from) === key(end) ? [l.from, l.to] : [l.to, l.from];
      put(carried(l, isVector(code) ? pair.map(indexAt) : [], wide), { line: l.n });
      visit(pair[1][0]);
    }
  };
  const chain = (id) => { // a line of matter, written against its arrow
    let last = id;
    const seen = new Set([id]);
    let round = false;
    for (let l = lineAt.get(`${last}:1`); l; l = lineAt.get(`${last}:1`)) {
      if (seen.has(l.to[0])) {
        round = true;
        break;
      }
      last = l.to[0];
      seen.add(last);
    }
    const mine = [];
    if (round) {
      closed++;
      put("(−1) Tr [");
    } else {
      const o = at.get(`${last}:1`);
      if (o) put(spinor(o), whose(o));
      else put("…", { end: [last, 1] });
      if (o) pairs.push([outer.indexOf(o)]);
    }
    for (let v = last; ;) {
      mine.push(v);
      drawn.add(v);
      const [into, out] = [got[v][0], anti(got[v][1])];
      const b = got[v].findIndex((code) => !isMatter(code));
      put(`(${matterRule(kind[v], into, out, isVector(got[v][b]) ? indexAt([v, b]) : "", got[v][b] === "g" ? colourAt([v, b]) : "")})`, { vertex: v });
      const l = lineAt.get(`${v}:0`);
      if (!l) {
        const o = at.get(`${v}:0`);
        if (o) put(spinor(o), whose(o));
        else put("…", { end: [v, 0] });
        if (o && pairs.at(-1)?.length === 1) pairs.at(-1).push(outer.indexOf(o));
        break;
      }
      drawn.add(l);
      put(carried(l, [], wide), { line: l.n });
      v = l.from[0];
      if (v === last) break;
    }
    if (round) put("]");
    return mine;
  };
  for (const o of outer) if (o.end) visit(o.end[0]);
  for (const v of board.vertices) visit(v.id);
  for (const o of outer) if (!o.end && kindOf(o.code).spin) put(isMatter(o.code) ? spinor(o) : `ε${o.out ? "*" : ""}(${o.name})`, whose(o), { wait: true });
  // What stands in front of it all
  const loops = inner.filter((l) => l.loop);
  const front = [];
  if (done) {
    const same = n.loops ? symmetry(board, got) : 1;
    if (same > 1) front.push({ top: "1", low: String(same), of: null, why: "same" });
    // Against the first diagram of the same reaction, whose own sign means nothing
    const few = is.ins.length <= 2 && is.ins.length + is.outs.length <= 5;
    const first = few ? reactionOf(is.ins, is.outs).diagrams[0]?.sign : null;
    const row = pairs.flat();
    let sign = 1;
    for (let i = 0; i < row.length; i++) for (let j = i + 1; j < row.length; j++) if (row[i] > row[j]) sign = -sign;
    if (first && sign !== first) front.push({ text: "(−1)", of: null, why: "swap" });
  }
  for (const l of loops) front.push({ pre: "∫", top: `d⁴${l.name}`, low: "(2π)⁴", of: { line: l.n }, why: "loop" });
  const momenta = { lines: Object.fromEntries([...outer.filter((o) => o.line !== undefined).map((o) => [o.line, o.name]), ...inner.map((l) => [l.n, l.name])]), ends: Object.fromEntries(outer.filter((o) => o.line === undefined).map((o) => [key(o.port ?? o.end), o.name])) };
  return {
    pieces: [...front, ...pieces], where: inner.filter((l) => l.vec && !l.loop).map((l) => ({ text: `${l.name} = ${sumOf(l.vec)}`, of: { line: l.n } })), momenta, done,
    n: done && is.index !== null ? is.index + 1 : null, of: done ? is.reaction?.diagrams.length ?? null : null, loops: n.loops, why: is.why ?? null, open: open.length, ghosts: loops.length > 0 && inner.some((l) => l.code === "g") && board.vertices.some((v) => v.kind === "ggg"),
    closed, parts: n.pieces,
  };
}
