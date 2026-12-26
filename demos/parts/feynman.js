// Feynman diagrams that are worked out and not only drawn: all tree diagrams of a reaction, found from the vertices in standard-model.js, and the amplitude of each as a
// complex number, from spinors and polarisation vectors for every combination of helicities. Unitary gauge, so every line is a particle. No closed formula for any
// reaction is used, so those in textbooks are a check on it: tests/js/demos/standard-model.test.mjs and tests/symbolic/standard-model.py.
//
// ħ = c = 1, GeV, metric (+ − − −), γ matrices in the chiral basis, i ℳ = the product of the rules. Every momentum here runs into a vertex.

import { PB, VERTICES, anti, kindOf, mixing, strengths, strong } from "./standard-model.js";

const { PI, abs, acos, cos, max, min, sin, sqrt } = Math;

// --- which diagrams there are ---------------------------------------------------------------------------------------------------
/** For lines that meet, by name: what can leave, as what enters the next vertex. A meeting of four gluons counts three times, once for each way of pairing their colours. */
const MEET = new Map();
for (const v of VERTICES) {
  for (const codes of v.lines) {
    codes.forEach((last, k) => {
      const rest = codes.filter((_, i) => i !== k).sort().join(" ");
      const ways = MEET.get(rest) ?? [];
      if (!ways.some((w) => w.vertex === v.id && w.out === anti(last))) ways.push({ vertex: v.id, out: anti(last) });
      MEET.set(rest, ways);
    });
  }
}
/** Whether lines with these names, all entering, make a vertex, and which. */
export const vertexFor = (codes) => MEET.get(codes.slice(1).sort().join(" "))?.find((w) => w.out === anti(codes[0]))?.vertex ?? null;

/** One line of a diagram and all that is behind it. `set` has a bit for each outer line in there. */
class Node {
  constructor(code, set, vertex, parts, pairing = 0) {
    Object.assign(this, { code, set, vertex, parts, pairing });
  }
  /** Written out, with the parts in one order whatever order they were found in. Two diagrams are the same if this is. */
  get text() {
    return (this.words ??= this.vertex ? `${this.code}(${this.parts.map((p) => p.text).sort().join(",")})` : String(Math.log2(this.set)));
  }
}

const known = new Map();
/** A reaction: what goes in, what comes out, and all its tree diagrams. Outer lines are numbered in that order. */
export function reactionOf(ins, outs) {
  const name = `${ins.join(" ")} > ${outs.join(" ")}`;
  if (!known.has(name)) known.set(name, build(ins, outs));
  return known.get(name);
}
function build(ins, outs) {
  const outer = [...ins, ...outs.map(anti)]; // as what enters
  const last = outer.length - 1;
  const all = (1 << last) - 1;
  const lines = Array.from({ length: all + 1 }, () => []);
  for (let i = 0; i < last; i++) lines[1 << i].push(new Node(outer[i], 1 << i, null, []));
  const parts = (set) => { // ways to split a set in two or three, each once
    const out = [];
    const low = set & -set;
    for (let a = (set - 1) & set; a; a = (a - 1) & set) {
      if (!(a & low)) continue;
      const rest = set ^ a;
      out.push([a, rest]);
      const next = rest & -rest;
      for (let b = (rest - 1) & rest; b; b = (b - 1) & rest) if (b & next) out.push([a, b, rest ^ b]);
    }
    return out;
  };
  for (let set = 1; set <= all; set++) {
    if (!(set & (set - 1))) continue;
    for (const split of parts(set)) {
      for (const nodes of product(split.map((s) => lines[s]))) {
        for (const { vertex, out } of MEET.get(nodes.map((n) => n.code).sort().join(" ")) ?? []) {
          for (const pairing of vertex === "gggg" ? [1, 2, 3] : [0]) lines[set].push(new Node(out, set, vertex, nodes, pairing));
        }
      }
    }
  }
  const found = new Map();
  for (const node of lines[all]) {
    if (node.code !== anti(outer[last]) || !node.vertex) continue;
    if (!found.has(node.text)) found.set(node.text, { text: node.text, terms: [] });
    found.get(node.text).terms.push(node);
  }
  const diagrams = [...found.values()].map((d) => ({ ...d, sign: sign(d.terms[0], outer), ...shape(d.terms[0], ins.length, last) }));
  diagrams.sort((a, b) => ORDER.indexOf(a.channel) - ORDER.indexOf(b.channel) || rank(a) - rank(b));
  let colour = outer.some((c) => kindOf(c).colours > 1) ? null : { colours: null, pick: null, which: null };
  const table = () => (colour ??= colourTable(outer, diagrams)); // only once a number is asked for, because five gluons have 32,768 choices of colour
  return {
    ins, outs, outer, diagrams,
    get colours() {
      return table().colours;
    },
    get pick() {
      return table().pick;
    },
    get which() {
      return table().which;
    },
  };
}
const product = (lists) => lists.reduce((all, list) => all.flatMap((a) => list.map((b) => [...a, b])), [[]]);
const ORDER = ["s", "t", "u", "contact", "decay", "tree"];
const rank = (d) => ["A", "g", "Z", "W+", "W-", "H"].indexOf(d.carrier) + 1 || 9;

/** Which way a diagram with four outer lines hangs together, and what runs in the middle. */
function shape(node, incoming, last) {
  const inner = [];
  const vertices = [node.vertex];
  const walk = (n) => {
    if (!n.vertex) return;
    if (n !== node) {
      inner.push(n);
      vertices.push(n.vertex);
    }
    n.parts.forEach(walk);
  };
  walk(node);
  const out = { inner: inner.map((n) => n.code), vertices, carrier: inner[0]?.code ?? null };
  if (incoming === 1) return { ...out, channel: "decay" };
  if (incoming !== 2 || last !== 3) return { ...out, channel: "tree" };
  if (!inner.length) return { ...out, channel: "contact" };
  const set = inner[0].set; // without outer line 3
  const together = [set, 15 ^ set].find((s) => s & 1);
  return { ...out, channel: together === 3 ? "s" : together === 5 ? "t" : "u" };
}

/** −1 for a diagram whose fermion lines pair up the outer fermions by an odd number of swaps, against the order in which they are numbered. */
function sign(node, outer) {
  const ends = [];
  const walk = (n) => { // the outer line at the far end of the fermion line that leaves by this one
    if (!n.vertex) return Math.log2(n.set);
    const f = n.parts.filter((p) => isFermion(p.code));
    const at = f.map((p) => [p.code, walk(p)]);
    n.parts.filter((p) => !isFermion(p.code)).forEach(walk);
    if (f.length === 2) {
      const [a, b] = at;
      ends.push(a[0].endsWith("~") ? [a[1], b[1]] : [b[1], a[1]]);
      return null;
    }
    return at[0]?.[1] ?? null;
  };
  const far = walk(node);
  const last = outer.length - 1;
  if (isFermion(outer[last])) ends.push(outer[last].endsWith("~") ? [last, far] : [far, last]);
  const row = ends.flat();
  let odd = 0;
  for (let i = 0; i < row.length; i++) for (let j = i + 1; j < row.length; j++) if (row[i] > row[j]) odd ^= 1;
  return odd ? -1 : 1;
}
const isFermion = (code) => kindOf(code).spin === 1 / 2;

// --- colour ---------------------------------------------------------------------------------------------------------------------
const R3 = 1 / sqrt(3);
/** The generators T^a of SU(3), a list of [row, column, re, im] each. */
const T = [
  [[0, 1, 0.5, 0], [1, 0, 0.5, 0]], [[0, 1, 0, -0.5], [1, 0, 0, 0.5]], [[0, 0, 0.5, 0], [1, 1, -0.5, 0]], [[0, 2, 0.5, 0], [2, 0, 0.5, 0]],
  [[0, 2, 0, -0.5], [2, 0, 0, 0.5]], [[1, 2, 0.5, 0], [2, 1, 0.5, 0]], [[1, 2, 0, -0.5], [2, 1, 0, 0.5]], [[0, 0, R3 / 2, 0], [1, 1, R3 / 2, 0], [2, 2, -R3, 0]],
];
/** f^abc as a list of [a, b, c, value], all orders. */
const F = [];
for (const [a, b, c, v] of [[0, 1, 2, 1], [0, 3, 6, 0.5], [0, 4, 5, -0.5], [1, 3, 5, 0.5], [1, 4, 6, 0.5], [2, 3, 4, 0.5], [2, 5, 6, -0.5], [3, 4, 7, sqrt(3) / 2], [5, 6, 7, sqrt(3) / 2]]) {
  for (const [x, y, z, s] of [[a, b, c, 1], [b, c, a, 1], [c, a, b, 1], [b, a, c, -1], [a, c, b, -1], [c, b, a, -1]]) F.push([x, y, z, s * v]);
}
const crossed = (a, b) => { // f^abc A_a B_b
  const out = new Float64Array(16);
  for (const [x, y, z, v] of F) {
    out[2 * z] += v * (a[2 * x] * b[2 * y] - a[2 * x + 1] * b[2 * y + 1]);
    out[2 * z + 1] += v * (a[2 * x] * b[2 * y + 1] + a[2 * x + 1] * b[2 * y]);
  }
  return out;
};
function colourOf(node, given, memo) {
  if (!node.vertex) return given[Math.log2(node.set)];
  if (memo.has(node)) return memo.get(node);
  const all = node.parts.map((p) => [p.code, colourOf(p, given, memo)]);
  const gluons = all.filter(([c]) => c === "g").map(([, v]) => v);
  const [q] = all.filter(([c]) => kindOf(c).colours === 3 && !c.endsWith("~")).map(([, v]) => v);
  const [r] = all.filter(([c]) => kindOf(c).colours === 3 && c.endsWith("~")).map(([, v]) => v);
  let out;
  if (node.vertex === "ggg") out = crossed(gluons[0], gluons[1]);
  else if (node.vertex === "gggg") {
    // The pairs that share an f, for the three pairings of the lines 1, 2, 3 and the one that leaves.
    const [a, b, c] = gluons;
    out = node.pairing === 1 ? crossed(crossed(a, b), c) : node.pairing === 2 ? crossed(crossed(a, c), b) : crossed(crossed(b, c), a);
  } else if (node.vertex === "ffg") {
    out = new Float64Array(q && r ? 16 : 6);
    const g = gluons[0];
    T.forEach((list, a) => list.forEach(([i, j, re, im]) => {
      if (q && r) { // r_i T_ij q_j
        const [x, y] = [r[2 * i] * q[2 * j] - r[2 * i + 1] * q[2 * j + 1], r[2 * i] * q[2 * j + 1] + r[2 * i + 1] * q[2 * j]];
        out[2 * a] += x * re - y * im;
        out[2 * a + 1] += x * im + y * re;
      } else {
        const [from, to, v] = q ? [j, i, q] : [i, j, r];
        const [x, y] = [re * g[2 * a] - im * g[2 * a + 1], re * g[2 * a + 1] + im * g[2 * a]];
        out[2 * to] += v[2 * from] * x - v[2 * from + 1] * y;
        out[2 * to + 1] += v[2 * from] * y + v[2 * from + 1] * x;
      }
    }));
  } else if (q && r) { // a quark and an antiquark that make something without colour
    out = new Float64Array(2);
    for (let i = 0; i < 3; i++) {
      out[0] += q[2 * i] * r[2 * i] - q[2 * i + 1] * r[2 * i + 1];
      out[1] += q[2 * i] * r[2 * i + 1] + q[2 * i + 1] * r[2 * i];
    }
    for (const [c, v] of all) if (kindOf(c).colours === 1) out = Float64Array.of(out[0] * v[0] - out[1] * v[1], out[0] * v[1] + out[1] * v[0]);
  } else {
    const [k, ...rest] = all.sort((a, b) => b[1].length - a[1].length).map(([, v]) => v);
    out = Float64Array.from(k);
    for (const v of rest) for (let i = 0; i < out.length; i += 2) [out[i], out[i + 1]] = [out[i] * v[0] - out[i + 1] * v[1], out[i] * v[1] + out[i + 1] * v[0]];
  }
  memo.set(node, out);
  return out;
}
/**
 * `colours` is Σ over all colours of c_i c_j* for each two terms, the average over those that come in not taken yet. `pick` has the c_i themselves, as re, im pairs, for one
 * choice of colours that as many terms as possible take part in, and `which` that choice: a number from 0 for each outer line, of three colours or of eight gluons.
 */
function colourTable(outer, diagrams) {
  const terms = diagrams.flatMap((d) => d.terms);
  const n = terms.length;
  const table = new Float64Array(2 * n * n);
  const unit = outer.map((c) => Array.from({ length: kindOf(c).colours }, (_, k) => {
    const v = new Float64Array(2 * kindOf(c).colours);
    v[2 * k] = 1;
    return v;
  }));
  let [pick, best, which] = [null, -1, null];
  for (const given of product(unit)) {
    const memo = new Map();
    const end = given.at(-1);
    const c = terms.map((t) => {
      const v = colourOf(t, given, memo);
      let [re, im] = [0, 0];
      for (let i = 0; i < v.length; i += 2) if (end[i]) [re, im] = [v[i], v[i + 1]];
      return [re, im];
    });
    const size = c.reduce((sum, [re, im]) => sum + min(Math.hypot(re, im), 0.25), 0);
    if (size > best + 1e-9) [pick, best, which] = [c, size, given.map((v) => v.indexOf(1) / 2)];
    for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) {
      table[2 * (i * n + j)] += c[i][0] * c[j][0] + c[i][1] * c[j][1];
      table[2 * (i * n + j) + 1] += c[i][1] * c[j][0] - c[i][0] * c[j][1];
    }
  }
  return { colours: table, pick, which };
}

// --- waves of the outer lines ---------------------------------------------------------------------------------------------------
/** Helicities a particle can have: twice the spin for a fermion, 0 for a scalar. A neutrino has only the left-handed one here. */
export function helicities(code) {
  const p = kindOf(code);
  if (p.kind === "higgs") return [0];
  if (p.kind === "neutrino") return [code.endsWith("~") ? 1 : -1];
  if (p.spin === 1 / 2) return [-1, 1];
  return p.mass ? [-1, 0, 1] : [-1, 1];
}
/** Two-component states with their spin along ±p. */
function along([x, y, z], h) {
  const size = Math.hypot(x, y, z);
  if (!size) return h > 0 ? [1, 0, 0, 0] : [0, 0, 1, 0];
  const [c, s] = [sqrt(max(0, (1 + z / size) / 2)), sqrt(max(0, (1 - z / size) / 2))];
  const t = Math.hypot(x, y);
  const [ex, ey] = t > 1e-14 * size ? [x / t, y / t] : [1, 0];
  return h > 0 ? [c, 0, s * ex, s * ey] : [-s * ex, s * ey, c, 0]; // re, im, re, im
}
/** What an outer line brings to its vertex. A fermion whose arrow enters is a column, and one whose arrow leaves a row. Momenta of outgoing particles are given as they are. */
function wave(code, p, h, out, pure) {
  const it = kindOf(code);
  const into = out ? p.map((v) => -v) : p;
  const line = out ? anti(code) : code;
  if (it.kind === "higgs") return { code: line, p: into, v: Float64Array.of(1, 0) };
  const size = Math.hypot(p[1], p[2], p[3]);
  if (it.spin === 1 / 2) {
    const plus = sqrt(p[0] + size);
    const minus = it.mass ? it.mass / plus : 0; // √(E − |p|), without the loss of digits
    const particle = !code.endsWith("~");
    const v = new Float64Array(8);
    const chi = along(p.slice(1), particle ? h : -h);
    // u = (√(p·σ) χ, √(p·σ̄) χ) and v = (√(p·σ) η, −√(p·σ̄) η)
    const [left, right] = particle ? (h > 0 ? [minus, plus] : [plus, minus]) : (h > 0 ? [plus, -minus] : [minus, -plus]);
    for (let i = 0; i < 4; i++) [v[i], v[4 + i]] = [left * chi[i], right * chi[i]];
    if (!line.endsWith("~")) return { code: line, p: into, v }; // a column: u for a particle that comes in, v for an antiparticle that goes out
    return { code: line, p: into, v: Float64Array.of(v[4], -v[5], v[6], -v[7], v[0], -v[1], v[2], -v[3]) }; // ψ† γ⁰
  }
  const v = new Float64Array(8);
  if (pure) { // its momentum in place of its polarisation: what gauge invariance says must come to nothing
    for (let i = 0; i < 4; i++) v[2 * i] = p[i] / p[0];
    return { code: line, p: into, v };
  }
  const t = Math.hypot(p[1], p[2]);
  const [ct, st] = size ? [p[3] / size, t / size] : [1, 0];
  const [cp, sp] = t > 1e-14 * size ? [p[1] / t, p[2] / t] : [1, 0];
  if (h === 0) {
    v[0] = size / it.mass;
    for (let i = 1; i < 4; i++) v[2 * i] = ((size ? p[i] / size : i === 3 ? 1 : 0) * p[0]) / it.mass;
  } else { // (∓ e_θ − i e_φ)/√2
    const r = 1 / sqrt(2);
    const [th, ph] = [[ct * cp, ct * sp, -st], [-sp, cp, 0]];
    for (let i = 0; i < 3; i++) {
      v[2 * i + 2] = -h * r * th[i];
      v[2 * i + 3] = (out ? 1 : -1) * r * ph[i];
    }
  }
  return { code: line, p: into, v };
}

// --- lines that meet ------------------------------------------------------------------------------------------------------------
/** (V·σ̄) or (V·σ) times a two-component column at `o` of `s`, times `c`, added to `out` at `at`. `up` is +1 for σ̄ = V⁰ + V·σ. */
function slash(out, at, v, up, s, o, cr, ci) {
  const [a0, b0, a1, b1, a2, b2, a3, b3] = v;
  // rows [V0 ± V3, ±(V1 − iV2)], [±(V1 + iV2), V0 ∓ V3]
  const [m0, n0, m1, n1] = [a0 + up * a3, b0 + up * b3, up * (a1 + b2), up * (b1 - a2)];
  const [m2, n2, m3, n3] = [up * (a1 - b2), up * (b1 + a2), a0 - up * a3, b0 - up * b3];
  const [x, y, z, w] = [s[o], s[o + 1], s[o + 2], s[o + 3]];
  const [p, q] = [m0 * x - n0 * y + m1 * z - n1 * w, m0 * y + n0 * x + m1 * w + n1 * z];
  const [r, t] = [m2 * x - n2 * y + m3 * z - n3 * w, m2 * y + n2 * x + m3 * w + n3 * z];
  out[at] += cr * p - ci * q;
  out[at + 1] += cr * q + ci * p;
  out[at + 2] += cr * r - ci * t;
  out[at + 3] += cr * t + ci * r;
}
/** The same for a row on the left. */
function hsals(out, at, v, up, s, o, cr, ci) {
  const [a0, b0, a1, b1, a2, b2, a3, b3] = v;
  const [m0, n0, m1, n1] = [a0 + up * a3, b0 + up * b3, up * (a1 + b2), up * (b1 - a2)];
  const [m2, n2, m3, n3] = [up * (a1 - b2), up * (b1 + a2), a0 - up * a3, b0 - up * b3];
  const [x, y, z, w] = [s[o], s[o + 1], s[o + 2], s[o + 3]];
  const [p, q] = [m0 * x - n0 * y + m2 * z - n2 * w, m0 * y + n0 * x + m2 * w + n2 * z];
  const [r, t] = [m1 * x - n1 * y + m3 * z - n3 * w, m1 * y + n1 * x + m3 * w + n3 * z];
  out[at] += cr * p - ci * q;
  out[at + 1] += cr * q + ci * p;
  out[at + 2] += cr * r - ci * t;
  out[at + 3] += cr * t + ci * r;
}
const dot = (a, b) => {
  let [re, im] = [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]];
  for (let i = 2; i < 8; i += 2) {
    re -= a[i] * b[i] - a[i + 1] * b[i + 1];
    im -= a[i] * b[i + 1] + a[i + 1] * b[i];
  }
  return [re, im];
};
const dotp = (a, p) => [a[0] * p[0] - a[2] * p[1] - a[4] * p[2] - a[6] * p[3], a[1] * p[0] - a[3] * p[1] - a[5] * p[2] - a[7] * p[3]];
const more = (out, v, [re, im]) => { // out += c v
  for (let i = 0; i < 8; i += 2) {
    out[i] += re * v[i] - im * v[i + 1];
    out[i + 1] += re * v[i + 1] + im * v[i];
  }
};
const morep = (out, p, [re, im]) => {
  for (let i = 0; i < 4; i++) {
    out[2 * i] += re * p[i];
    out[2 * i + 1] += im * p[i];
  }
};
const times = (v, cr, ci) => {
  for (let i = 0; i < v.length; i += 2) [v[i], v[i + 1]] = [v[i] * cr - v[i + 1] * ci, v[i] * ci + v[i + 1] * cr];
  return v;
};
const isVector = (code) => kindOf(code).spin === 1;

/** The strengths of a fermion with a boson, left- and right-handed, with the i of the rule in front: [left, right] times i. */
function hands(vertex, f, k) {
  if (vertex === "ffA") return [-k.e * f.Q, -k.e * f.Q];
  if (vertex === "ffg") return [k.gs, k.gs];
  return [-k.gz * (f.T3 - f.Q * k.s2), k.gz * f.Q * k.s2];
}
const triple = (vertex, k) => (vertex === "WWA" ? [0, k.e] : vertex === "WWZ" ? [0, k.g * k.cos] : [k.gs, 0]);

/** What leaves a vertex, before it travels: the rule of the vertex with all but one of its lines filled in, as a wave of the line that is left. */
function meet(vertex, lines, out, p, k, pairing) {
  const wave = joined(vertex, lines, out, p, k, pairing);
  if (vertex !== "ffW") return wave;
  // Quarks mix: V where the up-type one leaves, V* where it enters.
  const quarks = [...lines.filter((l) => isFermion(l.code)).map((l) => l.code), ...(isFermion(out) ? [anti(out)] : [])];
  const up = quarks.find((c) => kindOf(c).T3 > 0);
  const [re, im] = mixing(kindOf(up).id, kindOf(quarks.find((c) => c !== up)).id);
  return re === 1 && !im ? wave : times(wave, re, up.endsWith("~") ? im : -im);
}
function joined(vertex, lines, out, p, k, pairing) {
  if (vertex.startsWith("ff")) {
    const col = lines.find((l) => isFermion(l.code) && !l.code.endsWith("~"));
    const row = lines.find((l) => l.code.endsWith("~"));
    const b = lines.find((l) => !isFermion(l.code));
    let left;
    let right;
    if (vertex === "ffH") {
      left = right = -kindOf((col ?? row).code).mass / k.v;
    } else if (vertex === "ffW") {
      left = -k.g / Math.SQRT2;
      right = 0;
    } else [left, right] = hands(vertex, kindOf((col ?? row).code), k);
    if (col && row) {
      if (vertex === "ffH") {
        let [re, im] = [0, 0];
        for (let i = 0; i < 8; i += 2) {
          re += row.v[i] * col.v[i] - row.v[i + 1] * col.v[i + 1];
          im += row.v[i] * col.v[i + 1] + row.v[i + 1] * col.v[i];
        }
        return Float64Array.of(-left * im, left * re);
      }
      // ψ̄ γ^μ (left P_L + right P_R) ψ = left χ₂ σ̄^μ ψ_L + right χ₁ σ^μ ψ_R
      const v = new Float64Array(8);
      for (const [c, at, o, s] of [[left, 4, 0, -1], [right, 0, 4, 1]]) {
        if (!c) continue;
        const [a, b1, d, e] = [row.v[at], row.v[at + 1], row.v[at + 2], row.v[at + 3]];
        const [x, y, z, w] = [col.v[o], col.v[o + 1], col.v[o + 2], col.v[o + 3]];
        const [ur, ui] = [a * x - b1 * y, a * y + b1 * x]; // χ₀ψ₀
        const [dr, di] = [d * z - e * w, d * w + e * z];
        const [xr, xi] = [a * z - b1 * w, a * w + b1 * z]; // χ₀ψ₁
        const [yr, yi] = [d * x - e * y, d * y + e * x]; // χ₁ψ₀
        v[0] += c * (ur + dr);
        v[1] += c * (ui + di);
        v[2] += s * c * (xr + yr);
        v[3] += s * c * (xi + yi);
        v[4] += s * c * (xi - yi); // −i χ₀ψ₁ + i χ₁ψ₀
        v[5] += s * c * (yr - xr);
        v[6] += s * c * (ur - dr);
        v[7] += s * c * (ui - di);
      }
      return times(v, 0, 1);
    }
    const line = col ?? row;
    const o = new Float64Array(8);
    if (vertex === "ffH") {
      const [re, im] = [-left * b.v[1], left * b.v[0]];
      for (let i = 0; i < 8; i++) o[i] = line.v[i];
      return times(o, re, im);
    }
    if (col) {
      slash(o, 4, b.v, 1, col.v, 0, 0, left);
      if (right) slash(o, 0, b.v, -1, col.v, 4, 0, right);
    } else {
      hsals(o, 0, b.v, 1, row.v, 4, 0, left);
      if (right) hsals(o, 4, b.v, -1, row.v, 0, 0, right);
    }
    return o;
  }
  if (vertex === "WWA" || vertex === "WWZ" || vertex === "ggg") {
    // Γ = (1·2)(p₁ − p₂)·3 + (2·3)(p₂ − p₃)·1 + (3·1)(p₃ − p₁)·2 for lines in the order W⁺ W⁻ V, or that of f^abc
    const order = vertex === "ggg" ? lines : [...lines].sort((a, b) => place(a.code) - place(b.code));
    const last = anti(out);
    const at = vertex === "ggg" ? 2 : place(last);
    // Γ does not change when its three lines go round, so the one that leaves can be last.
    const [a, b] = at === 2 ? order : at === 0 ? order : [order[1], order[0]];
    const v = new Float64Array(8);
    const diff = a.p.map((x, i) => x - b.p[i]);
    const q = p.map((x) => -x); // what is left enters with this
    const [ab, qa, qb] = [dot(a.v, b.v), dotp(a.v, b.p.map((x, i) => x - q[i])), dotp(b.v, q.map((x, i) => x - a.p[i]))];
    morep(v, diff, ab);
    more(v, b.v, qa);
    more(v, a.v, qb);
    return times(v, ...triple(vertex, k));
  }
  const V = lines.filter((l) => isVector(l.code));
  const S = lines.filter((l) => !isVector(l.code));
  if (vertex === "gggg") {
    // −i g_s² f^abe f^cde (g^ac g^bd − g^ad g^bc) and its two like. With the colours as in colourOf, a, b, c and the one that leaves, d.
    const [a, b, c] = pairing === 1 ? V : pairing === 2 ? [V[0], V[2], V[1]] : [V[1], V[2], V[0]];
    const v = new Float64Array(8);
    more(v, b.v, dot(a.v, c.v));
    more(v, a.v, dot(b.v, c.v).map((x) => -x));
    return times(v, 0, -(k.gs ** 2));
  }
  if (["WWWW", "WWZZ", "WWAA", "WWAZ"].includes(vertex)) {
    // c (2 (1·2)(3·4) − (1·3)(2·4) − (1·4)(2·3)), where 1 and 2 are the pair that is alike: W⁺W⁺, or the two W beside other bosons
    const c = vertex === "WWWW" ? k.g ** 2 : -(vertex === "WWZZ" ? (k.g * k.cos) ** 2 : vertex === "WWAA" ? k.e ** 2 : k.e * k.g * k.cos);
    const last = anti(out);
    const like = vertex === "WWWW" ? (x) => x === last : last.startsWith("W") ? (x) => x.startsWith("W") : (x) => !x.startsWith("W");
    const mate = V.find((l) => like(l.code));
    const [x, y] = V.filter((l) => l !== mate);
    const v = new Float64Array(8);
    more(v, mate.v, dot(x.v, y.v).map((s) => 2 * s));
    more(v, x.v, dot(mate.v, y.v).map((s) => -s));
    more(v, y.v, dot(mate.v, x.v).map((s) => -s));
    return times(v, 0, c);
  }
  // The Higgs with two bosons, or with itself: i c times the metric, or alone
  const m = kindOf(vertex.startsWith("WW") ? "W+" : vertex.startsWith("ZZ") ? "Z" : "H").mass;
  const c = (vertex.startsWith("HH") ? -3 : 2) * m * m / (k.v ** (lines.length - 1));
  let [re, im] = [0, c];
  for (const s of S) [re, im] = [re * s.v[0] - im * s.v[1], re * s.v[1] + im * s.v[0]];
  if (V.length === 2) {
    const [x, y] = dot(V[0].v, V[1].v);
    return Float64Array.of(x * re - y * im, x * im + y * re);
  }
  return V.length ? times(Float64Array.from(V[0].v), re, im) : Float64Array.of(re, im);
}
const place = (code) => (code === "W+" ? 0 : code === "W-" ? 1 : 2);

/** A line on its way from one vertex to the next. */
function travel(v, code, p, k) {
  const it = kindOf(code);
  const m = it.mass;
  const p2 = p[0] ** 2 - p[1] ** 2 - p[2] ** 2 - p[3] ** 2;
  const [a, b] = [p2 - m * m, k.widths && p2 > 0 && it.width ? m * it.width : 0];
  const [dr, di] = [a / (a * a + b * b), -b / (a * a + b * b)];
  if (it.spin === 1 / 2) { // i (q̸ + m)/(q² − m²), with q along the arrow
    const out = new Float64Array(8);
    const arrow = code.endsWith("~") ? -1 : 1;
    const q = Float64Array.of(arrow * p[0], 0, arrow * p[1], 0, arrow * p[2], 0, arrow * p[3], 0);
    if (arrow > 0) {
      slash(out, 0, q, -1, v, 4, 1, 0);
      slash(out, 4, q, 1, v, 0, 1, 0);
    } else {
      hsals(out, 4, q, -1, v, 0, 1, 0);
      hsals(out, 0, q, 1, v, 4, 1, 0);
    }
    if (m) for (let i = 0; i < 8; i++) out[i] += m * v[i];
    return times(out, -di, dr);
  }
  if (it.kind === "higgs") return times(v, -di, dr);
  if (m) { // −i (g − pp/m²)/(p² − m²)
    const along = dotp(v, p);
    morep(v, p, [-along[0] / (m * m), -along[1] / (m * m)]);
  }
  const run = it.kind === "photon" && k.run ? k.run(p2) : 1;
  return times(v, di * run, -dr * run);
}

// --- amplitudes -----------------------------------------------------------------------------------------------------------------
/**
 * ℳ of each diagram for one set of momenta and every combination of helicities. `momenta` are those of the particles as they are, in the order of the reaction. Returns
 * { helicities, terms }: for each combination a list of re, im pairs, one for each term of each diagram, signs of swapped fermions included. `pure` is an outer photon or
 * gluon that gets its momentum in place of its polarisation.
 */
export function amplitudes(reaction, momenta, k, { pure = -1, only = null } = {}) {
  const { ins, outs, diagrams } = reaction;
  const names = [...ins, ...outs];
  const last = names.length - 1;
  const choices = names.map((code, i) => (i === pure ? [1] : only?.[i] ? helicities(code).filter((h) => only[i].includes(h)) : helicities(code)));
  const waves = names.map((code, i) => choices[i].map((h) => wave(code, momenta[i], h, i >= ins.length, i === pure)));
  const sizes = choices.map((c) => c.length);
  const memo = new Map(); // a line depends only on the helicities behind it
  const at = new Array(names.length).fill(0);
  const lineOf = (node) => {
    if (!node.vertex) return waves[Math.log2(node.set)][at[Math.log2(node.set)]];
    let key = 0;
    for (let i = 0; i < last; i++) if (node.set & (1 << i)) key = key * 3 + at[i];
    let mine = memo.get(node);
    if (!mine) memo.set(node, (mine = []));
    if (mine[key]) return mine[key];
    const lines = node.parts.map(lineOf);
    const p = [0, 1, 2, 3].map((j) => lines.reduce((s, l) => s + l.p[j], 0));
    const v = meet(node.vertex, lines, node.code, p, k, node.pairing);
    return (mine[key] = { code: node.code, p, v: node.set === (1 << last) - 1 ? v : travel(v, node.code, p, k) });
  };
  const all = diagrams.flatMap((d) => d.terms.map((t) => [t, d.sign]));
  const terms = [];
  const list = [];
  for (let c = 0, end = sizes.reduce((a, b) => a * b, 1); c < end; c++) {
    let r = c;
    for (let i = last; i >= 0; i--) {
      at[i] = r % sizes[i];
      r = Math.floor(r / sizes[i]);
    }
    const w = waves[last][at[last]].v;
    const out = new Float64Array(2 * all.length);
    all.forEach(([node, s], j) => {
      const { v } = lineOf(node);
      let [re, im] = [0, 0];
      if (v.length === 8 && isVector(node.code)) [re, im] = dot(v, w);
      else {
        for (let i = 0; i < v.length; i += 2) {
          re += v[i] * w[i] - v[i + 1] * w[i + 1];
          im += v[i] * w[i + 1] + v[i + 1] * w[i];
        }
      }
      [out[2 * j], out[2 * j + 1]] = [s * im, -s * re]; // ℳ = −i times the product of the rules
    });
    terms.push(out);
    list.push(at.map((h, i) => choices[i][h]));
  }
  return { helicities: list, terms };
}

/**
 * The parts of |ℳ|², summed over helicities and colours that go out and averaged over those that come in: a square table whose entry i, j is what diagrams i and j make
 * together. The sum of the whole table is |ℳ|², and that of some rows and the same columns what those diagrams alone would give. `only` picks helicities for some of the outer
 * lines, as in `amplitudes`: the average is then over those of them that come in.
 */
export function squared(reaction, momenta, k, options) {
  const { ins, diagrams, colours } = reaction;
  const { terms } = amplitudes(reaction, momenta, k, options);
  const n = diagrams.length;
  const owner = diagrams.flatMap((d, i) => d.terms.map(() => i));
  const m = owner.length;
  const out = new Float64Array(n * n);
  for (const t of terms) {
    for (let i = 0; i < m; i++) for (let j = 0; j < m; j++) {
      const [re, im] = [t[2 * i] * t[2 * j] + t[2 * i + 1] * t[2 * j + 1], t[2 * i + 1] * t[2 * j] - t[2 * i] * t[2 * j + 1]];
      out[owner[i] * n + owner[j]] += colours ? re * colours[2 * (i * m + j)] - im * colours[2 * (i * m + j) + 1] : re;
    }
  }
  // Neutrinos come with one helicity, so there is nothing to average over.
  const share = ins.reduce((s, code, i) => s * max(helicities(code).filter((h) => options?.only?.[i]?.includes(h) ?? true).length, 1) * kindOf(code).colours, 1);
  for (let i = 0; i < out.length; i++) out[i] /= share;
  return out;
}
/**
 * One complex number for each diagram, as [re, im], for one choice of helicities and, where there are colours, of those too: { list, helicities }. They are turned together so
 * that the first that is not 0 points along +x: only the angles between them mean anything. `spins` has a helicity for each outer line, or null where it is left open. Of the
 * choices that are left it is the one that brings most diagrams to bear.
 */
export function picked(reaction, momenta, k, spins = null) {
  const { diagrams, pick } = reaction;
  const { terms, helicities: all } = amplitudes(reaction, momenta, k, spins ? { only: spins.map((h) => (h === null ? null : [h])) } : {});
  const owner = diagrams.flatMap((d, i) => d.terms.map(() => i));
  const lists = terms.map((t) => {
    const list = diagrams.map(() => [0, 0]);
    owner.forEach((d, j) => {
      const [a, b] = [t[2 * j], t[2 * j + 1]];
      const [c, e] = pick?.[j] ?? [1, 0];
      list[d] = [list[d][0] + a * c - b * e, list[d][1] + a * e + b * c];
    });
    return list;
  });
  const long = (v) => Math.hypot(v[0], v[1]);
  const most = max(...lists.flat().map(long)) || 1;
  // A choice whose diagrams cancel to nothing never happens, so any other comes before it.
  const sumOf = (list) => list.reduce((s, v) => [s[0] + v[0], s[1] + v[1]], [0, 0]);
  const worth = lists.map((list) => [...list, sumOf(list)].reduce((sum, v) => sum + min(long(v) / most, 0.3), long(sumOf(list)) > 1e-6 * max(...list.map(long)) ? list.length : 0));
  const best = worth.reduce((a, w, i) => (w > worth[a] + 1e-9 ? i : a), 0);
  const list = lists[best];
  const [a, b] = list.find((v) => long(v) > 1e-12 * max(...list.map(long))) ?? [1, 0];
  const l = long([a, b]);
  return { list: list.map(([re, im]) => [(re * a + im * b) / l, (im * a - re * b) / l]), helicities: all[best] };
}
export const arrows = (...given) => picked(...given).list;
/** The sum of a table over the diagrams that are `on`, or over all. */
export function total(table, on = null) {
  const n = sqrt(table.length);
  let sum = 0;
  for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) if (!on || (on[i] && on[j])) sum += table[i * n + j];
  return sum;
}

// --- rates ----------------------------------------------------------------------------------------------------------------------
const masses = (reaction) => [...reaction.ins, ...reaction.outs].map((c) => kindOf(c).mass);
/** How fast each of two particles moves about their common middle at an energy E: |p|, or 0 where there is not enough energy. */
export const momentum = (E, a, b) => (E <= a + b ? 0 : sqrt((E * E - (a + b) ** 2) * (E * E - (a - b) ** 2)) / (2 * E));
/** Four momenta of two in, two out, about their common middle, along z and at an angle θ to it. */
export function collide(reaction, E, theta) {
  const [a, b, c, d] = masses(reaction);
  const [p, q] = [momentum(E, a, b), momentum(E, c, d)];
  const [s, z] = [sin(theta), cos(theta)];
  return [[Math.hypot(p, a), 0, 0, p], [Math.hypot(p, b), 0, 0, -p], [Math.hypot(q, c), q * s, 0, q * z], [Math.hypot(q, d), -q * s, 0, -q * z]];
}
/**
 * Four momenta for any reaction: what comes in along z, about the common middle, or one alone at rest, and what goes out all with the same |p|. Two fly apart back to back, and more
 * as evenly as they can: three in a plane at 120°, four to the corners of a tetrahedron. The first goes at an angle θ to z. Null where the energy is not enough.
 */
export function placed(reaction, E, theta) {
  const { ins, outs } = reaction;
  if (ins.length === 2 && outs.length === 2) return E > threshold(reaction) ? collide(reaction, E, theta) : null;
  const all = masses(reaction);
  const [a, b] = all;
  const out = all.slice(ins.length);
  const n = out.length;
  const M = ins.length === 1 ? a : E;
  if (n < 2 || M <= out.reduce((x, y) => x + y, 0) || (ins.length === 2 && E <= a + b)) return null;
  let p = M / n; // Newton's steps to Σ √(p² + m²) = M come down to it from above, where the sum bends upwards
  for (let i = 0; i < 60; i++) p -= (out.reduce((s, m) => s + Math.hypot(p, m), 0) - M) / out.reduce((s, m) => s + p / Math.hypot(p, m), 0);
  const [s, c] = [sin(theta), cos(theta)];
  const [low, wide] = [-1 / (n - 1), sqrt(max(0, 1 - 1 / (n - 1) ** 2))];
  const ways = [[s, 0, c], ...Array.from({ length: n - 1 }, (_, j) => {
    const [y, e] = [wide * cos((2 * PI * j) / (n - 1)), wide * sin((2 * PI * j) / (n - 1))].map((v) => (abs(v) < 1e-15 ? 0 : v));
    return [low * s + e * c, y, low * c - e * s];
  })];
  const q = ins.length === 2 ? momentum(E, a, b) : 0;
  return [...(ins.length === 2 ? [[Math.hypot(q, a), 0, 0, q], [Math.hypot(q, b), 0, 0, -q]] : [[M, 0, 0, 0]]), ...ways.map((d, i) => [Math.hypot(p, out[i]), ...d.map((v) => p * v)])];
}
/** The least energy at which there is anything to see. */
export const threshold = (reaction) => {
  const m = masses(reaction);
  const n = reaction.ins.length;
  return max(m.slice(0, n).reduce((a, b) => a + b, 0), m.slice(n).reduce((a, b) => a + b, 0));
};
const alike = (outs) => {
  const seen = {};
  return outs.reduce((n, c) => n * (seen[c] = (seen[c] ?? 0) + 1), 1);
};
/** dσ/dΩ about the common middle, in picobarns, as a table over the diagrams. */
export function angular(reaction, E, theta, k, options) {
  const [a, b, c, d] = masses(reaction);
  const [p, q] = [momentum(E, a, b), momentum(E, c, d)];
  if (!p || !q) return new Float64Array(reaction.diagrams.length ** 2);
  const out = squared(reaction, collide(reaction, E, theta), k, options);
  const by = (PB * q) / (64 * PI * PI * E * E * p);
  return out.map((v) => v * by);
}

const nodes = new Map();
/** Points and weights of Gauss and Legendre on [−1, 1]. */
export function gauss(n) {
  if (nodes.has(n)) return nodes.get(n);
  const [x, w] = [new Float64Array(n), new Float64Array(n)];
  for (let i = 0; i < n; i++) {
    let z = cos((PI * (i + 0.75)) / (n + 0.5));
    let slope = 1;
    for (let k = 0; k < 50; k++) {
      let [a, b] = [1, 0];
      for (let j = 1; j <= n; j++) [a, b] = [((2 * j - 1) * z * a - (j - 1) * b) / j, a];
      slope = (n * (z * a - b)) / (z * z - 1);
      const step = a / slope;
      z -= step;
      if (abs(step) < 1e-15) break;
    }
    x[i] = -z;
    w[i] = 2 / ((1 - z * z) * slope * slope);
  }
  nodes.set(n, { x, w });
  return nodes.get(n);
}
export function integral(f, a, b, n = 32) {
  const { x, w } = gauss(n);
  let sum = 0;
  for (let i = 0; i < n; i++) sum += w[i] * f((a + b) / 2 + ((b - a) / 2) * x[i]);
  return ((b - a) / 2) * sum;
}

/** The largest lines in the middle of t and u diagrams have at ±cos θ a pole outside the range, at this nearest place. Infinity without any. */
function pole(reaction, E) {
  const [a, b, c, d] = masses(reaction);
  const [p, q] = [momentum(E, a, b), momentum(E, c, d)];
  let near = Infinity;
  for (const { channel, inner } of reaction.diagrams) {
    if (channel !== "t" && channel !== "u") continue;
    const m = kindOf(inner[0]).mass;
    const [out, other] = channel === "t" ? [c, d] : [d, c];
    // m² − t at cos θ = 0, over what t changes from there to straight on
    const middle = m * m - (a * a + out * out - (Math.hypot(p, a) * (E * E + out * out - other * other)) / E);
    near = Math.min(near, middle / (2 * p * q));
  }
  return near;
}
/** Whether something light can go straight on or straight back at this energy, so that the rate grows there without a useful bound. */
export function peaked(reaction, E) {
  if (reaction.ins.length !== 2 || reaction.outs.length !== 2) return false;
  const [a, b, c, d] = masses(reaction);
  return (pole(reaction, E) - 1) * 2 * momentum(E, a, b) * momentum(E, c, d) < Math.min(1e-3 * E * E, 0.3);
}
/** Where the sum over angles then stops: |cos θ| below this. */
export const CUT = 0.9;

/** σ in picobarns as a table over the diagrams, for |cos θ| below `cut`. Two alike in the end count once. */
export function crossSection(reaction, E, k, { cut = 1, points = 16, ...options } = {}) {
  const n = reaction.diagrams.length;
  const out = new Float64Array(n * n);
  if (E <= threshold(reaction)) return out;
  const { x, w } = gauss(points);
  // Steps that are even in artanh(cos θ/c₀), with the pole at c₀, flatten what rises towards it.
  const c0 = max(pole(reaction, E), 1 + 1e-12);
  const wide = Number.isFinite(c0) ? Math.atanh(cut / c0) : 0;
  for (let i = 0; i < points; i++) {
    const c = wide ? c0 * Math.tanh(wide * x[i]) : cut * x[i];
    const weight = 2 * PI * w[i] * (wide ? c0 * wide * (1 - (c / c0) ** 2) : cut);
    const part = angular(reaction, E, acos(c), k, options);
    for (let j = 0; j < out.length; j++) out[j] += weight * part[j];
  }
  const same = alike(reaction.outs);
  return same > 1 ? out.map((v) => v / same) : out;
}

/**
 * Whether a decay into three sends out light or a gluon. The softer that is, the more often it happens, without end, and only together with loops, or with a least energy that a
 * detector sees, is there a number. The lab has neither, so such a decay has no `width`.
 */
export const endless = ({ ins, outs }) => ins.length === 1 && outs.length > 2 && outs.some((c) => c === "A" || c === "g");
/** Of three that come out, the two that a line inside can really turn into, and that line: { order, inner }, or the order as it is. */
function real(reaction, M) {
  const [, ...m] = masses(reaction);
  let best = { order: [0, 1, 2], inner: null };
  const walk = (node) => {
    if (!node.vertex) return;
    const outside = node.set & 1 ? ~(node.set >> 1) & 7 : node.set >> 1; // bit 0 is the one that falls apart, and the last never stands in a set
    const pair = [0, 1, 2].filter((i) => outside & (1 << i));
    const inner = kindOf(node.code);
    if (pair.length === 2 && inner.width) {
      const [third] = [0, 1, 2].filter((i) => !pair.includes(i));
      if (inner.mass > m[pair[0]] + m[pair[1]] && inner.mass < M - m[third] && !(best.inner?.mass >= inner.mass)) best = { order: [...pair, third], inner };
    }
    node.parts.forEach(walk);
  };
  reaction.diagrams.forEach((d) => d.terms.forEach(walk));
  return best;
}
/**
 * The rate of a decay in GeV, as a table over the diagrams: into two, or into three. How what falls apart is turned makes no difference to that, so `only` can pick helicities of
 * what comes out, and one for what falls apart changes nothing: the rate is the average over all of them, which each has.
 */
export function width(reaction, k, { points = 16, ...options } = {}) {
  if (options.only) options.only = options.only.map((h, i) => (i ? h : null)); // the integral below holds the directions still, and is right for the average alone
  const [M, ...m] = masses(reaction);
  const n = reaction.diagrams.length;
  const same = alike(reaction.outs);
  if (m.length === 2) {
    const p = momentum(M, m[0], m[1]);
    if (!p) return new Float64Array(n * n);
    const out = squared(reaction, [[M, 0, 0, 0], [Math.hypot(p, m[0]), 0, 0, p], [Math.hypot(p, m[1]), 0, 0, -p]], k, options);
    return out.map((v) => (v * p) / (8 * PI * M * M * same));
  }
  // Three: over the Dalitz plot, the squared mass s of a pair and the angle in it. Without a preferred spin nothing else matters. If a line inside can be real, its pair is taken,
  // with steps that are even in arctan((s − m²)/mΓ).
  const out = new Float64Array(n * n);
  if (M <= m[0] + m[1] + m[2]) return out;
  if (endless(reaction)) throw new RangeError(`${reaction.ins} into ${reaction.outs.join(" ")}: how often it happens has no bound, the softer the light the more. Ask \`endless\` first`);
  const { x, w } = gauss(points);
  const { order, inner } = real(reaction, M);
  const [a, b, d] = order.map((i) => m[i]);
  const place = [0, 1, 2].map((i) => order.indexOf(i));
  const [low, high] = [(a + b) ** 2, (M - d) ** 2];
  const [mid, thin] = inner ? [inner.mass ** 2, inner.mass * inner.width] : [0, 0];
  const [from, to] = inner ? [low, high].map((s) => Math.atan((s - mid) / thin)) : [low, high];
  for (let i = 0; i < points; i++) {
    const u = (from + to) / 2 + ((to - from) / 2) * x[i];
    const s12 = inner ? mid + thin * Math.tan(u) : u;
    const step = (((to - from) / 2) * w[i]) * (inner ? ((s12 - mid) ** 2 + thin ** 2) / thin : 1);
    const r = sqrt(s12);
    const [q, p3] = [momentum(r, a, b), momentum(M, r, d)];
    const boost = [Math.hypot(p3, r) / r, p3 / r]; // the pair moves along +z, the third along −z
    for (let j = 0; j < points; j++) {
      const [c, s] = [x[j], sqrt(1 - x[j] ** 2)];
      const move = (E, z, t) => [boost[0] * E + boost[1] * z, t, 0, boost[0] * z + boost[1] * E];
      const three = [move(Math.hypot(q, a), q * c, q * s), move(Math.hypot(q, b), -q * c, -q * s), [Math.hypot(p3, d), 0, 0, -p3]];
      const part = squared(reaction, [[M, 0, 0, 0], ...place.map((i) => three[i])], k, options);
      // dΓ = |ℳ|² q p₃ /(8 (2π)³ M² ) d√s₁₂ d cos θ, which is the usual formula in s₁₂ and s₂₃
      const weight = (step * w[j] * q * p3) / (2 * r * 8 * (2 * PI) ** 3 * M * M * same);
      for (let l = 0; l < out.length; l++) out[l] += weight * part[l];
    }
  }
  return out;
}

// --- which strengths a reaction asks for ----------------------------------------------------------------------------------------
/**
 * The strengths fit for a reaction at an energy. Light and electrons alone have the slow charge. Fermions that meet through a photon or a Z have the angle that is measured,
 * and `run`, which lets the photon's strength grow with what it carries. Everything with a W, a Z or a Higgs on the outside needs vertices that fit together exactly.
 */
export function fitting(reaction, E, run = null) {
  const kinds = reaction.outer.map((c) => kindOf(c).kind);
  const matter = kinds.every((x) => ["quark", "lepton", "neutrino"].includes(x));
  const inner = reaction.diagrams.flatMap((d) => d.inner.map((c) => kindOf(c).kind));
  const light = !inner.some((x) => ["W", "Z", "higgs"].includes(x)) && kinds.every((x) => ["quark", "lepton", "photon", "gluon"].includes(x));
  const k = strengths(light ? "slow" : matter && !inner.includes("W") ? "pole" : "weak", max(E, 1));
  return { ...k, gs: sqrt(4 * PI * strong(max(E, 1))), run: k.scheme === "pole" ? run : null, widths: !kinds.some((x) => ["W", "Z"].includes(x)) };
}
