// Gauge theories by the list: choose a group, fermions and scalars, and ask whether the quantum theory can exist (its anomalies) and how its couplings run (one loop).
// Any product of simple groups and U(1)s, any representation. Everything but the running itself is exact, in fractions.
// In JavaScript only: it stands beside qmkit.js and is no part of the library that every implementation has. docs/gauge.md says more.
//
//     import { theory, anomalies, beta, run } from "./gauge.js";
//     const t = theory({ group: { colour: "SU(3)", Y: "U(1)" }, fermions: { q: { colour: "3", Y: "2/3" }, p: { colour: "3bar", Y: "-2/3" } } });
//     anomalies(t).free; // true

// --- fractions ------------------------------------------------------------------------------------------------------------------
const size = (a) => (a < 0n ? -a : a);
const gcd = (a, b) => { while (b) [a, b] = [b, a % b]; return size(a); };

/** A fraction that is never rounded. `String(f)` is "-19/6", `Number(f)` the nearest number, and in JSON it is the string. */
export class Fraction {
  constructor(n, d = 1n) {
    if (d === 0n) throw new RangeError("gauge: a fraction with 0 below the line");
    const g = gcd(n, d) * (d < 0n ? -1n : 1n);
    this.n = n / g;
    this.d = d / g;
    Object.freeze(this);
  }
  /** From a whole number, a string such as "-1/6" or "0.5", or a fraction. Not from a number like 0.1666, which is not the sixth it looks like. */
  static of(v) {
    if (v instanceof Fraction) return v;
    if (typeof v === "bigint") return new Fraction(v);
    if (typeof v === "number" && Number.isSafeInteger(64 * v)) return new Fraction(BigInt(64 * v), 64n);
    const [, sign, whole, digits = "", below = "1"] = /^\s*([-+−]?)(\d+)(?:\.(\d+)|\/(\d+))?\s*$/u.exec(typeof v === "string" ? v : "") ?? [];
    if (whole === undefined) throw new TypeError(`gauge: write ${JSON.stringify(v)} as a whole number or as a string such as "1/6"`);
    return new Fraction(BigInt(whole + digits) * (sign === "-" || sign === "−" ? -1n : 1n), BigInt(below) * 10n ** BigInt(digits.length));
  }
  plus(o) { const b = Fraction.of(o); return new Fraction(this.n * b.d + b.n * this.d, this.d * b.d); }
  minus(o) { return this.plus(Fraction.of(o).times(-1)); }
  times(o) { const b = Fraction.of(o); return new Fraction(this.n * b.n, this.d * b.d); }
  over(o) { const b = Fraction.of(o); return new Fraction(this.n * b.d, this.d * b.n); }
  is(o) { const b = Fraction.of(o); return this.n === b.n && this.d === b.d; }
  get zero() { return this.n === 0n; }
  valueOf() { return Number(this.n) / Number(this.d); }
  toString() { return this.d === 1n ? `${this.n}` : `${this.n}/${this.d}`; }
  toJSON() { return `${this}`; }
}
const F = Fraction.of;
const ZERO = F(0);
const total = (list) => list.reduce((s, v) => s.plus(v), ZERO);

// --- simple groups --------------------------------------------------------------------------------------------------------------
// By Dynkin's diagram. A[i][j] = 2(αᵢ, αⱼ)/(αⱼ, αⱼ), with Bourbaki's numbering, and long roots have the length √2.
const links = (n) => Array.from({ length: n - 1 }, (_, i) => [i, i + 1]);
const DIAGRAMS = {
  A: (n) => ({ edges: links(n), half: [] }),
  B: (n) => ({ edges: links(n), half: [n - 1] }),
  C: (n) => ({ edges: links(n), half: Array.from({ length: n - 1 }, (_, i) => i) }),
  D: (n) => ({ edges: [...links(n - 1), [n - 3, n - 1]], half: [] }),
  E: (n) => ({ edges: [[0, 2], [1, 3], ...links(n).slice(2)], half: [] }),
  F: () => ({ edges: links(4), half: [2, 3] }),
  G: () => ({ edges: [[0, 1]], half: [0], short: F("2/3") }),
};
/** The most that a rank may be. Nothing breaks beyond it, but sums over roots grow with its square. */
const RANK = 24;

/** Which simple group a name means: SU(n), SO(n) or Spin(n), Sp(2n) with the even number in it, G2, F4, E6, E7, E8. Small ones that are the same get one name.
 * What is worked out depends on the Lie algebra alone, so a name stands for the largest group that has it: SO(10) is Spin(10) here and has the spinor 16, and SO(3) has the doublet of SU(2). */
function named(name) {
  const [, kind, digits] = /^\s*(SU|SO|Spin|Sp|G|F|E)\s*\(?\s*(\d+)\s*\)?\s*$/iu.exec(name) ?? [];
  const n = Number(digits);
  const k = kind?.toUpperCase();
  if (k === "SU" && n >= 2) return ["A", n - 1];
  if (k === "SP" && n >= 2 && n % 2 === 0) return n === 2 ? ["A", 1] : ["C", n / 2];
  if (k === "SO" || k === "SPIN") {
    if (n === 3) return ["A", 1];
    if (n === 5) return ["C", 2];
    if (n === 6) return ["A", 3];
    if (n >= 7) return n % 2 ? ["B", (n - 1) / 2] : ["D", n / 2];
  }
  if ((k === "G" && n === 2) || (k === "F" && n === 4) || (k === "E" && n >= 6 && n <= 8)) return [k, n];
  throw new RangeError(`gauge: ${JSON.stringify(name)} is not U(1), SU(n), SO(n) with n = 3 or n > 4, Sp(2n), G2, F4, E6, E7 or E8`);
}

const groups = new Map();
/** A simple group: its type and rank, how many gauge bosons it has (`dim`), and `adjoint`, the C₂ or index of the adjoint, which is n for SU(n). */
export function group(name) {
  const [type, rank] = named(name);
  if (rank > RANK) throw new RangeError(`gauge: ${name} has the rank ${rank}, and ${RANK} is the most`);
  const key = type + rank;
  if (groups.has(key)) return groups.get(key);
  const { edges, half, short = F("1") } = DIAGRAMS[type](rank);
  const each = Array.from({ length: rank }, (_, i) => i);
  const square = each.map((i) => (half.includes(i) ? short : F(2))); // (αᵢ, αᵢ)
  const cartan = each.map((i) => each.map((j) => (i === j ? 2 : 0)));
  for (const [i, j] of edges) {
    const long = Math.max(Number(square[i]), Number(square[j]));
    cartan[i][j] = -Math.round(long / Number(square[j]));
    cartan[j][i] = -Math.round(long / Number(square[i]));
  }
  // Every positive root, from the simple ones up: β + αⱼ is one if the string of roots through β along αⱼ goes on upwards.
  const known = new Set();
  let layer = each.map((i) => each.map((j) => (i === j ? 1 : 0)));
  const roots = [];
  while (layer.length) {
    for (const r of layer) { known.add(`${r}`); roots.push(r); }
    const next = new Map();
    for (const r of layer) for (const j of each) {
      let down = 0;
      const low = [...r];
      while ((low[j]--, known.has(`${low}`))) down++;
      if (down - each.reduce((s, i) => s + r[i] * cartan[i][j], 0) > 0) { const up = r.with(j, r[j] + 1); next.set(`${up}`, up); }
    }
    layer = [...next.values()];
  }
  const weights = inverse(cartan); // ωᵢ = Σⱼ weights[i][j] αⱼ
  const it = {
    type, rank, dim: 2 * roots.length + rank, name: { A: `SU(${rank + 1})`, B: `SO(${2 * rank + 1})`, C: `Sp(${2 * rank})`, D: `SO(${2 * rank})` }[type] ?? key,
    cartan, roots, square, gram: weights.map((row) => row.map((v, j) => v.times(square[j]).over(2))), // (ωᵢ, ωⱼ)
    height: weights.map((row) => total(row)), // (ωᵢ, ρ∨)
  };
  const top = roots.at(-1);
  it.highest = each.map((j) => top.reduce((s, v, i) => s + v * cartan[i][j], 0));
  it.adjoint = casimir(it, it.highest);
  groups.set(key, Object.freeze(it));
  return it;
}
function inverse(matrix) {
  const n = matrix.length;
  const m = matrix.map((row, i) => [...row.map(F), ...row.map((_, j) => F(i === j ? 1 : 0))]);
  for (let c = 0; c < n; c++) {
    const p = m.findIndex((row, r) => r >= c && !row[c].zero);
    [m[c], m[p]] = [m[p], m[c]];
    m[c] = m[c].map((v) => v.over(m[c][c]));
    for (let r = 0; r < n; r++) if (r !== c && !m[r][c].zero) { const by = m[r][c]; m[r] = m[r].map((v, k) => v.minus(m[c][k].times(by))); }
  }
  return m.map((row) => row.slice(n));
}

// --- representations ------------------------------------------------------------------------------------------------------------
/** C₂ = (λ, λ + 2ρ)/2. */
const casimir = (g, labels) => total(labels.flatMap((a, i) => (a ? labels.map((b, j) => g.gram[i][j].times(a * (b + 2))) : []))).over(2);
/** Weyl's formula: the product over the positive roots of (λ + ρ, α)/(ρ, α). */
function dimension(g, labels) {
  let [up, down] = [1n, 1n];
  for (const r of g.roots) {
    let [a, b] = [ZERO, ZERO];
    r.forEach((v, i) => { if (v) { a = a.plus(g.square[i].times(v * (labels[i] + 1))); b = b.plus(g.square[i].times(v)); } });
    const f = a.over(b);
    up *= f.n;
    down *= f.d;
  }
  if (up / down > LARGE) throw new RangeError(`gauge: [${labels}] of ${g.name} has more than ${LARGE} states`);
  return Number(up / down);
}
/** The most states that a field may have. Up to here every sum starts from whole numbers that JavaScript holds exactly. */
const LARGE = 10n ** 12n;
/** Σ (l + ρ)³ about the mean, over the rows l of the Young diagram of SU(n). */
function cubes(labels) {
  const n = labels.length + 1;
  const row = Array.from({ length: n }, (_, k) => labels.slice(k).reduce((s, v) => s + v, 0) + n - 1 - k);
  const mean = F(row.reduce((s, v) => s + v, 0)).over(n);
  return total(row.map((v) => { const x = F(v).minus(mean); return x.times(x).times(x); }));
}
/** What the diagram's mirror makes of the labels, which is the conjugate representation. */
const mirrored = ({ type, rank }, a) => (type === "A" ? a.toReversed() : type === "D" && rank % 2 ? a.with(-1, a.at(-2)).with(-2, a.at(-1)) : type === "E" && rank === 6 ? [a[5], a[1], a[4], a[3], a[2], a[0]] : a);

/** All labels with this many states, for a name such as "10". Every label that grows makes more states. */
function search(g, dim) {
  if (g.rank === 1) return [[dim - 1]];
  const found = [];
  const walk = (labels, from) => {
    const d = dimension(g, labels);
    if (d === dim) found.push(labels);
    if (d < dim) for (let i = from; i < g.rank; i++) walk(labels.with(i, labels[i] + 1), i);
  };
  walk(Array(g.rank).fill(0), 0);
  return found;
}
/** Labels from a name: "1", "adj", a number of states such as "10", or "10bar" for the conjugate. For SU(n) the one without a bar is the one with fewer upper indices. */
function labelsOf(g, name) {
  if (Array.isArray(name)) {
    if (name.length !== g.rank || !name.every((v) => Number.isInteger(v) && v >= 0 && v < 1e4)) throw new RangeError(`gauge: ${g.name} needs ${g.rank} labels, whole numbers from 0 up, not [${name}]`);
    return name.map(Number);
  }
  const [, digits, bar] = /^\s*(\d+|adj)\s*(bar|\*)?\s*$/u.exec(String(name)) ?? [];
  if (!digits) throw new RangeError(`gauge: ${JSON.stringify(name)} is no representation. Write the number of states, "10" or "10bar", "adj", or the Dynkin labels as a list`);
  const flip = (labels) => (bar ? mirrored(g, labels) : labels);
  if (digits === "adj") return [...g.highest];
  const dim = Number(digits);
  if (dim > 1e5) throw new RangeError(`gauge: write a representation with ${dim} states by its Dynkin labels`);
  if (dim === 1) return Array(g.rank).fill(0);
  if (g.type === "A") { // k lower indices, all alike or none alike
    const unit = (i, by = 1) => Array(g.rank).fill(0).with(i, by);
    const usual = [...Array.from({ length: Math.floor((g.rank + 1) / 2) }, (_, i) => unit(i)), unit(0, 2)].find((l) => dimension(g, l) === dim);
    if (usual) return flip(usual);
  }
  const all = search(g, dim);
  if (all.length === 1) return all[0];
  if (g.type === "D" && g.rank % 2 && dim === 2 ** (g.rank - 1)) return flip(all.find((l) => l.at(-1) === 1 && l.reduce((s, v) => s + v) === 1)); // SO(10): 16 is [0,0,0,0,1]
  if (g.type === "E" && dim === 27) return flip([1, 0, 0, 0, 0, 0]);
  if (!all.length) throw new RangeError(`gauge: ${g.name} has no irreducible representation with ${dim} states`);
  throw new RangeError(`gauge: ${g.name} has ${all.length} representations with ${dim} states. Write the Dynkin labels of one: ${all.map((l) => `[${l}]`).join(", ")}`);
}

/**
 * An irreducible representation of a simple group, by name or Dynkin labels.
 *   dim        how many states
 *   index      T, with tr(tᵃtᵇ) = T δᵃᵇ, 1/2 for the smallest of SU(n)
 *   cubic      A, with tr(tᵃ{tᵇ, tᶜ}) = A dᵃᵇᶜ/2, 1 for the smallest of SU(n). Only SU(n) from 3 up has it, for all others it is 0
 *   casimir    C₂, with Σ tᵃtᵃ = C₂
 *   kind       "real", "pseudoreal" or "complex"
 */
export function representation(name, which) {
  const g = typeof name === "string" ? group(name) : name;
  const labels = labelsOf(g, which);
  const dim = dimension(g, labels);
  const c2 = casimir(g, labels);
  const conjugate = mirrored(g, labels);
  const cubic = g.type === "A" && g.rank > 1 ? cubes(labels).times(dim).over(cubes([1, ...Array(g.rank - 1).fill(0)]).times(g.rank + 1)) : ZERO;
  const twice = total(labels.map((v, i) => g.height[i].times(2 * v)));
  const kind = `${conjugate}` !== `${labels}` ? "complex" : Number(twice) % 2 ? "pseudoreal" : "real";
  return { labels, dim, index: c2.times(dim).over(g.dim), cubic, casimir: c2, conjugate, kind };
}

// --- a theory -------------------------------------------------------------------------------------------------------------------
const WORDS = new Set(["copies", "mass", "hand", "real"]);
const U1 = /^\s*U\s*\(?\s*1\s*\)?\s*$/iu;

/**
 * A theory from a plain object, which is also its file format as JSON.
 *   group      { name: "SU(3)", … }, each factor under a name of your own
 *   fermions   { name: { factor: representation or charge, copies: 3, mass: 1000, hand: "right" }, … }. What is not said is a singlet, or the charge 0
 *   scalars    the same, with real: true for a field without an antiparticle
 * A fermion is one Weyl spinor, left-handed unless `hand` says otherwise. A `mass`, in the unit of the scales that are asked for later, means that the field counts only above it.
 */
export function theory(model) {
  const { name = "", group: factors, fermions = {}, scalars = {} } = model ?? {};
  if (!factors || typeof factors !== "object" || Array.isArray(factors) || !Object.keys(factors).length) throw new TypeError("gauge: a theory needs a group, such as { colour: \"SU(3)\", Y: \"U(1)\" }");
  const simple = [];
  const abelian = [];
  for (const [key, value] of Object.entries(factors)) {
    if (WORDS.has(key) || !/^\p{L}/u.test(key)) throw new RangeError(`gauge: a factor of the group can't be called ${JSON.stringify(key)}`);
    if (U1.test(value)) abelian.push(key);
    else simple.push({ name: key, group: group(value) });
  }
  const field = (spin) => ([id, spec]) => {
    for (const key of Object.keys(spec)) if (!WORDS.has(key) && !Object.hasOwn(factors, key)) throw new RangeError(`gauge: ${id} has a charge under ${JSON.stringify(key)}, which is not in the group`);
    const { copies = 1, mass = 0, hand = "left", real = false } = spec;
    if (!Number.isInteger(copies) || copies < 0) throw new RangeError(`gauge: ${id} needs a whole number of copies`);
    if (!Number.isFinite(mass) || mass < 0) throw new RangeError(`gauge: the mass of ${id} has to be a number from 0 up`);
    if (spin ? real !== false : hand !== "left") throw new RangeError(`gauge: ${id} is a ${spin ? "fermion, and only a scalar can be real" : "scalar, and only a fermion has a hand"}`);
    if (hand !== "left" && hand !== "right") throw new RangeError(`gauge: ${id} is left- or right-handed`);
    const turn = hand === "right"; // the antiparticle of a right-handed fermion is left-handed
    const parts = simple.map(({ name: k, group: g }) => { const r = representation(g, spec[k] ?? "1"); return turn ? representation(g, r.conjugate) : r; });
    const charges = abelian.map((k) => F(spec[k] ?? 0).times(turn ? -1 : 1));
    const dim = parts.reduce((s, r) => s * r.dim, 1);
    if (dim > LARGE) throw new RangeError(`gauge: ${id} has more than ${LARGE} states`);
    const charged = charges.some((q) => !q.zero);
    const kind = charged || parts.some((r) => r.kind === "complex") ? "complex" : parts.filter((r) => r.kind === "pseudoreal").length % 2 ? "pseudoreal" : "real";
    if (real && kind !== "real") throw new RangeError(`gauge: ${id} can't be a real scalar, because its representation is ${kind}`);
    return Object.freeze({ id, copies, mass, real, parts, charges, dim, kind });
  };
  const it = { name, simple, abelian, fermions: Object.entries(fermions).map(field(true)), scalars: Object.entries(scalars).map(field(false)), model };
  const alone = massless(it);
  if (alone.length) throw new RangeError(`gauge: ${alone.join(", ")} can't have ${alone.length > 1 ? "those masses" : "that mass"}: no mass term keeps the symmetry without a partner in the conjugate representation, with the same mass`);
  return Object.freeze(it);
}
const keyOf = (field, flip = false) => JSON.stringify([field.parts.map((r) => (flip ? r.conjugate : r.labels)), field.charges.map((q) => (flip ? q.times(-1) : q))]);
/** The fermions whose `mass` the symmetry forbids: mass terms join a representation with its conjugate, and a pseudoreal one, whose own mass term is 0, with a second copy. */
function massless({ fermions }) {
  const out = [];
  for (const mass of new Set(fermions.filter((f) => f.mass && f.copies).map((f) => f.mass))) {
    const here = fermions.filter((f) => f.mass === mass);
    const count = (key) => here.filter((f) => keyOf(f) === key).reduce((s, f) => s + f.copies, 0);
    for (const f of here) if (f.copies && (f.kind === "complex" ? count(keyOf(f)) !== count(keyOf(f, true)) : f.kind === "pseudoreal" && count(keyOf(f)) % 2)) out.push(f.id);
  }
  return out;
}
const ready = (t) => (t?.simple && t.abelian ? t : theory(t));

// --- anomalies ------------------------------------------------------------------------------------------------------------------
/**
 * Whether the gauge symmetry survives in the quantum theory. Each condition is a sum over the left-handed fermions that has to be 0:
 *   cubic      three bosons of one SU(n), n > 2: Σ A
 *   mixed      two bosons of a simple group and one of a U(1): Σ T q
 *   charges    three bosons of U(1)s, not all different ones necessarily: Σ q q′ q″
 *   gravity    a U(1) boson and two gravitons: Σ q
 *   global     Witten's: the number of doublets of SU(2), or of what stands for them in Sp(2n), has to be even: Σ 2T
 * Each sum is over states, so a colour triplet counts three times in the others' conditions. `shares` says what each field brings.
 * There are no others for these groups on ordinary (spin) spacetimes, as far as triangle diagrams and Witten's argument go.
 */
export function anomalies(from) {
  const { simple, abelian, fermions } = ready(from);
  const conditions = [];
  const add = (kind, factors, value) => {
    const shares = fermions.map((f) => ({ field: f.id, value: value(f).times(f.copies) })).filter((s) => !s.value.zero);
    const sum = total(shares.map((s) => s.value));
    conditions.push({ kind, factors, sum, ok: kind === "global" ? sum.d === 1n && sum.n % 2n === 0n : sum.zero, shares });
  };
  const others = (f, i) => f.dim / f.parts[i].dim;
  simple.forEach(({ name, group: g }, i) => {
    if (g.type === "A" && g.rank > 1) add("cubic", [name], (f) => f.parts[i].cubic.times(others(f, i)));
    if (g.type === "C" || (g.type === "A" && g.rank === 1)) add("global", [name], (f) => f.parts[i].index.times(2 * others(f, i)));
    abelian.forEach((u, a) => add("mixed", [name, u], (f) => f.parts[i].index.times(f.charges[a]).times(others(f, i))));
  });
  abelian.forEach((u, a) => {
    add("gravity", [u], (f) => f.charges[a].times(f.dim));
    for (let b = a; b < abelian.length; b++) for (let c = b; c < abelian.length; c++) add("charges", [u, abelian[b], abelian[c]], (f) => f.charges[a].times(f.charges[b]).times(f.charges[c]).times(f.dim));
  });
  return { free: conditions.every((c) => c.ok), conditions };
}

// --- running --------------------------------------------------------------------------------------------------------------------
/**
 * The one-loop coefficients, dg/d ln μ = b g³/16π²: b = −11/3 C₂(adjoint) + 2/3 Σ T over Weyl fermions + 1/3 Σ T over complex scalars, half that for real ones.
 * For U(1)s, where T is q², they are a table with b[u][v] from q_u q_v, because one U(1) can leak into another. `above` leaves out what is heavier.
 */
export function beta(from, { above = Infinity } = {}) {
  const { simple, abelian, fermions, scalars } = ready(from);
  const all = [...fermions.map((f) => [f, F("2/3")]), ...scalars.map((f) => [f, F(f.real ? "1/6" : "1/3")])].filter(([f]) => f.mass <= above);
  const sum = (value) => total(all.map(([f, w]) => value(f).times(w).times(f.copies)));
  return {
    simple: Object.fromEntries(simple.map(({ name, group: g }, i) => [name, g.adjoint.times("-11/3").plus(sum((f) => f.parts[i].index.times(f.dim / f.parts[i].dim)))])),
    abelian: Object.fromEntries(abelian.map((u, a) => [u, Object.fromEntries(abelian.map((v, b) => [v, sum((f) => f.charges[a].times(f.charges[b]).times(f.dim))]))])),
  };
}

/**
 * Whether the fermions could be whole multiplets of one bigger simple group in which every factor sits with index 1, as SU(3) and SU(2) do in SU(5): then every factor has the same Σ T, and each U(1)
 * charge a `scale` that makes Σ (q² · scale) the same too. That scale is 3/5 for hypercharge. Needed, but not enough. Null if it can't be. A factor can also sit in a bigger group with
 * another index, as SU(2) does twice over in diag(U, U), and null doesn't rule that out.
 */
export function alike(from) {
  const { simple, abelian, fermions } = ready(from);
  const sum = (value) => total(fermions.map((f) => value(f).times(f.copies)));
  const indices = simple.map((_, i) => sum((f) => f.parts[i].index.times(f.dim / f.parts[i].dim)));
  if (!indices.length || indices[0].zero || indices.some((v) => !v.is(indices[0]))) return null;
  const crossed = (a, b) => sum((f) => f.charges[a].times(f.charges[b]).times(f.dim));
  if (abelian.some((_, a) => crossed(a, a).zero || abelian.some((__, b) => b < a && !crossed(a, b).zero))) return null;
  return { index: indices[0], scales: Object.fromEntries(abelian.map((u, a) => [u, indices[0].over(crossed(a, a))])) };
}

/**
 * The couplings at every scale, to one loop. `alpha` gives α = g²/4π of each factor at the scale `at`, for the charges as they are written, and `mixing` what 1/α has between two U(1)s
 * there, as { "Y,X": 0.1 }, 0 if left out. 1/α changes by −b/2π for each unit of ln μ, and b changes at the mass of each field.
 *   inverse(mu)  1/α of each factor. Below 0 means that μ is beyond the scale where the coupling has become infinite, so that nothing here holds
 *   poles        where that happens, as { factor, log10, above }: `above` is true for a Landau pole, false for a force that gets strong on the way down. U(1)s that leak
 *                into each other have one together, called "Y,X", where the matrix 1/α stops being positive. That is before any entry on its diagonal is 0
 * The whole group is taken to be unbroken all along.
 */
export function run(from, { at, alpha }, { mixing = {} } = {}) {
  const t = ready(from);
  const start = {};
  const slots = [...t.simple.map(({ name }) => [name]), ...t.abelian.flatMap((u, a) => t.abelian.slice(a).map((v) => (u === v ? [u] : [u, v])))];
  if (!(at > 0) || !Number.isFinite(at)) throw new RangeError("gauge: `at` has to be a scale above 0");
  for (const s of slots) {
    const key = `${s}`;
    if (s.length === 1 && !(alpha?.[key] > 0 && Number.isFinite(alpha[key]))) throw new RangeError(`gauge: alpha.${key} has to be a number above 0`);
    start[key] = s.length === 1 ? 1 / alpha[key] : Number(mixing[key] ?? mixing[`${s.toReversed()}`] ?? 0);
  }
  const edges = [...new Set([...t.fermions, ...t.scalars].filter((f) => f.mass > 0 && f.copies).map((f) => f.mass))].sort((a, b) => a - b);
  const slopes = [0, ...edges].map((m) => { const b = beta(t, { above: m }); return Object.fromEntries(slots.map((s) => [`${s}`, Number(s.length === 1 && s[0] in b.simple ? b.simple[s[0]] : b.abelian[s[0]][s.at(-1)])])); });
  const logs = edges.map(Math.log);
  /** ∫ b d ln μ from `at` to μ. */
  const gathered = (key, to) => {
    const [a, b] = [Math.log(at), to].sort((x, y) => x - y);
    const s = slopes.reduce((sum, b1, k) => sum + b1[key] * Math.max(0, Math.min(b, logs[k] ?? Infinity) - Math.max(a, k ? logs[k - 1] : -Infinity)), 0);
    return to < Math.log(at) ? -s : s;
  };
  const line = (key, ln) => start[key] - gathered(key, ln) / (2 * Math.PI);
  const poles = [];
  // From `at` up or down to the first place where a coupling is infinite: a number, or for U(1)s a matrix, that falls in straight pieces until it is 0 somewhere.
  for (const names of [...t.simple.map(({ name }) => [name]), ...joined(t.abelian, (u, v) => start[`${u},${v}`] || slopes.some((b) => b[`${u},${v}`]))]) {
    const table = (values) => names.map((u, i) => names.map((v, j) => values[i <= j ? (u === v ? u : `${u},${v}`) : `${v},${u}`]));
    if (!positive(table(start))) throw new RangeError(`gauge: the mixing between ${names.join(" and ")} is too large for these couplings`);
    for (const way of [1, -1]) {
      let ln = Math.log(at);
      let left = table(start);
      for (let k = logs.filter((l) => (way > 0 ? l <= ln : l < ln)).length; k >= 0 && k < slopes.length; k += way) {
        const end = way > 0 ? logs[k] ?? Infinity : k ? logs[k - 1] : -Infinity;
        const fall = table(slopes[k]).map((row) => row.map((b) => (way * b) / (2 * Math.PI))); // for each unit of ln μ on the way
        const there = Math.abs(end - ln);
        const far = reach(left, fall);
        if (far <= there && far < Infinity) { poles.push({ factor: names.join(), log10: (ln + way * far) / Math.LN10, above: way > 0 }); break; }
        if (there < Infinity) left = left.map((row, i) => row.map((v, j) => v - fall[i][j] * there));
        ln = end;
      }
    }
  }
  return {
    theory: t, at, slopes: [0, ...edges].map((from_, k) => ({ from: from_, b: slopes[k] })), poles,
    inverse: (mu) => Object.fromEntries(slots.map((s) => [`${s}`, line(`${s}`, Math.log(mu))])),
  };
}

/** The names in groups, where two are together if something joins them, or joins both to a third. */
function joined(names, linked) {
  const out = [];
  for (const name of names) {
    const mine = out.filter((g) => g.some((o) => linked(o, name)));
    const all = [...mine.flat(), name];
    out.splice(0, out.length, ...out.filter((g) => !mine.includes(g)), names.filter((n) => all.includes(n)));
  }
  return out;
}
/** Whether a symmetric matrix has only eigenvalues above 0: whether its Cholesky factor exists. */
function positive(matrix) {
  const l = matrix.map(() => []);
  return matrix.every((row, i) => {
    for (let j = 0; j < i; j++) l[i][j] = (row[j] - l[j].slice(0, j).reduce((s, v, k) => s + v * l[i][k], 0)) / l[j][j];
    const square = row[i] - l[i].reduce((s, v) => s + v * v, 0);
    l[i][i] = Math.sqrt(square);
    return square > 0;
  });
}
/** The first t > 0 at which `m − t fall` is no longer positive, or Infinity. No later than where an entry on the diagonal is 0, and with one entry just there. */
function reach(m, fall) {
  let high = Math.min(...m.map((row, i) => (fall[i][i] > 0 ? row[i] / fall[i][i] : Infinity)));
  if (m.length === 1 || high === Infinity) return high; // charges add up to a fall without negative eigenvalues, so with nothing on its diagonal it is 0
  let low = 0;
  for (let i = 0; i < 100 && low < high; i++) {
    const t = (low + high) / 2;
    if (t === low || t === high) break;
    if (positive(m.map((row, a) => row.map((v, b) => v - t * fall[a][b])))) low = t; else high = t;
  }
  return high;
}

/**
 * Where two couplings are equal, for a run and two of its factors, as { log10, inverse }, or null if nowhere between `low` and `high`, or only past a pole.
 * `scales` multiplies the squares of U(1) charges, { Y: "3/5" } for hypercharge in SU(5).
 */
export function crossing(r, one, two, { scales = {}, low = 1, high = 1e30 } = {}) {
  const gap = (l) => { const v = r.inverse(10 ** l); return v[one] * Number(F(scales[one] ?? 1)) - v[two] * Number(F(scales[two] ?? 1)); };
  const stops = [low, high, ...r.slopes.map((s) => s.from).filter((m) => m > low && m < high)].map(Math.log10).sort((a, b) => a - b);
  for (let i = 1; i < stops.length; i++) { // straight between two stops
    const [a, b] = [gap(stops[i - 1]), gap(stops[i])];
    if (a * b > 0 || a === b) continue;
    const l = stops[i - 1] + ((stops[i] - stops[i - 1]) * a) / (a - b);
    const past = r.poles.some((p) => p.factor.split(",").some((f) => f === one || f === two) && (p.above ? l >= p.log10 : l <= p.log10));
    if (!past) return { log10: l, inverse: r.inverse(10 ** l)[one] * Number(F(scales[one] ?? 1)) };
  }
  return null;
}
