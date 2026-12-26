// Noughts and crosses played with quantum gates: the state of nine spins, the rules, and players for the computer. What draws it is in
// demos/gate-noughts.js, and docs/gate-noughts.md derives and tests it.
//
// Every gate here takes an arrow along an axis to one along an axis, or links two such spins with a CNOT. So the state of all nine is always
// a stabiliser state: nine products of X, Y and Z, each with a sign, whose value is certain. That is exact, and takes 27 small numbers in
// place of 512 amplitudes.

import { LINES } from "./noughts-rules.js";

export { LINES };
const BOXES = [0, 1, 2, 3, 4, 5, 6, 7, 8];
export const ALL = 511;
const H = Math.SQRT1_2;

/**
 * The gates by name. `axis` and `turn` say how each turns an arrow, in radians. Up is a cross and down is a nought.
 * A quarter turn goes the way that a right hand's fingers curl round the axis.
 */
export const GATES = {
  x: { label: "X", axis: [1, 0, 0], turn: Math.PI, does: "half a turn about x" },
  xp: { label: "√X", axis: [1, 0, 0], turn: Math.PI / 2, does: "a quarter turn about x" },
  xm: { label: "√X†", axis: [1, 0, 0], turn: -Math.PI / 2, does: "a quarter turn about x, the other way" },
  y: { label: "Y", axis: [0, 1, 0], turn: Math.PI, does: "half a turn about y" },
  yp: { label: "√Y", axis: [0, 1, 0], turn: Math.PI / 2, does: "a quarter turn about y" },
  ym: { label: "√Y†", axis: [0, 1, 0], turn: -Math.PI / 2, does: "a quarter turn about y, the other way" },
  z: { label: "Z", axis: [0, 0, 1], turn: Math.PI, does: "half a turn about z" },
  zp: { label: "S", axis: [0, 0, 1], turn: Math.PI / 2, does: "a quarter turn about z" },
  zm: { label: "S†", axis: [0, 0, 1], turn: -Math.PI / 2, does: "a quarter turn about z, the other way" },
  h: { label: "H", axis: [H, 0, H], turn: Math.PI, does: "swaps x and z" },
  cnot: { label: "CNOT", pair: true, does: "flips the second box where the first is down" },
  measure: { label: "Measure", does: "up or down, and the box is locked" },
};
export const NAMES = Object.keys(GATES);
const TURNS = NAMES.filter((g) => GATES[g].axis);

// --- the state: x parts at 0 to 8, z parts at 9 to 17, signs at 18 to 26. Both parts in a box are a Y. ----------------------------------------
/** Nine spins, each along an axis: `[axis, sign]` with axis 1, 2 or 3 for x, y or z. */
export function spins(arrows) {
  const t = Array(27).fill(0);
  arrows.forEach(([axis, sign], a) => {
    t[a] = axis < 3 ? 1 << a : 0;
    t[9 + a] = axis > 1 ? 1 << a : 0;
    t[18 + a] = sign < 0 ? 1 : 0;
  });
  return t;
}
function hadamard(t, a) {
  const m = 1 << a;
  for (let i = 0; i < 9; i++) {
    const [x, z] = [t[i] & m, t[9 + i] & m];
    if (x && z) t[18 + i] ^= 1;
    else if (x !== z) {
      t[i] ^= m;
      t[9 + i] ^= m;
    }
  }
}
function quarter(t, a) { // about z
  const m = 1 << a;
  for (let i = 0; i < 9; i++) {
    if (!(t[i] & m)) continue;
    if (t[9 + i] & m) t[18 + i] ^= 1;
    t[9 + i] ^= m;
  }
}
/** Half a turn about x with `part` 9, and about z with 0: the signs of what does not commute with it. */
function half(t, a, part) {
  for (let i = 0; i < 9; i++) t[18 + i] ^= (t[part + i] >> a) & 1;
}
function controlled(t, a, b) {
  for (let i = 0; i < 9; i++) {
    const [xa, xb, za, zb] = [(t[i] >> a) & 1, (t[i] >> b) & 1, (t[9 + i] >> a) & 1, (t[9 + i] >> b) & 1];
    t[18 + i] ^= xa & zb & (xb ^ za ^ 1);
    t[i] ^= xa << b;
    t[9 + i] ^= zb << a;
  }
}
/** The state after a gate, `t` itself left as it was. `b` is the box that a CNOT flips. */
export function gate(t, name, a, b) {
  const out = t.slice();
  switch (name) {
    case "x": half(out, a, 9); break;
    case "z": half(out, a, 0); break;
    case "y": half(out, a, 9); half(out, a, 0); break;
    case "h": hadamard(out, a); break;
    case "xp": case "xm":
      hadamard(out, a);
      quarter(out, a);
      hadamard(out, a);
      if (name === "xm") half(out, a, 9);
      break;
    case "yp": case "ym":
      hadamard(out, a);
      half(out, a, name === "yp" ? 9 : 0);
      break;
    case "zp": case "zm":
      quarter(out, a);
      if (name === "zm") half(out, a, 0);
      break;
    case "cnot": controlled(out, a, b); break;
    default: throw new RangeError(`there is no gate called ${name}`);
  }
  return out;
}
const bits = (v) => {
  let n = 0;
  for (; v; v &= v - 1) n++;
  return n;
};
/** Row i becomes the product of rows i and j, which commute, with its sign. */
function multiply(t, i, j) {
  const [x1, z1, x2, z2] = [t[j], t[9 + j], t[i], t[9 + i]];
  const [y, x, z] = [x1 & z1, x1 & ~z1, z1 & ~x1];
  const plus = bits(y & z2 & ~x2) + bits(x & z2 & x2) + bits(z & x2 & ~z2);
  const minus = bits(y & x2 & ~z2) + bits(x & z2 & ~x2) + bits(z & x2 & z2);
  t[18 + i] = ((2 * t[18 + i] + 2 * t[18 + j] + plus - minus) & 3) >> 1;
  t[i] ^= x1;
  t[9 + i] ^= z1;
}
function exchange(t, i, j) {
  if (i !== j) for (const k of [0, 9, 18]) [t[k + i], t[k + j]] = [t[k + j], t[k + i]];
}
/** The same state with its rows in their one simplest form, so that two states are the same where these are. `pivots[i]` is the column of row i. */
export function reduced(t) {
  const out = t.slice();
  const pivots = [];
  for (let c = 0; c < 18 && pivots.length < 9; c++) {
    const [part, m] = c < 9 ? [0, 1 << c] : [9, 1 << (c - 9)];
    const r = pivots.length;
    let p = r;
    while (p < 9 && !(out[part + p] & m)) p++;
    if (p === 9) continue;
    exchange(out, p, r);
    for (let i = 0; i < 9; i++) if (i !== r && out[part + i] & m) multiply(out, i, r);
    pivots.push(c);
  }
  return { rows: out, pivots };
}
/** What a product of X parts `x` and Z parts `z` is certain to give: 1, −1, or 0 if it is not certain. It is worked out from `reduced(t)`. */
export function certain({ rows, pivots }, x, z) {
  for (let i = 0; i < 9; i++) if ((bits(rows[i] & z) + bits(rows[9 + i] & x)) & 1) return 0;
  const it = Array(27).fill(0); // row 0 collects the product, row 1 holds the one to take in
  for (let i = 0; i < 9; i++) {
    const c = pivots[i];
    if (!(((c < 9 ? x : z) >> c % 9) & 1)) continue;
    for (const k of [0, 9, 18]) it[k + 1] = rows[k + i];
    multiply(it, 0, 1);
  }
  return it[18] ? -1 : 1;
}
/** The arrow of each box, `[axis, sign]`, or null for one that is entangled and has none of its own. */
export function arrows(t) {
  const it = reduced(t);
  return BOXES.map((a) => {
    for (let axis = 1; axis <= 3; axis++) {
      const sign = certain(it, axis < 3 ? 1 << a : 0, axis > 1 ? 1 << a : 0);
      if (sign) return [axis, sign];
    }
    return null;
  });
}
/** 1 if box `a` is certain to be found up, −1 for down, 0 if either can happen, which is then as likely as the other. */
export function sure(t, a) {
  for (let i = 0; i < 9; i++) if ((t[i] >> a) & 1) return 0;
  return certain(reduced(t), 0, 1 << a);
}
/** Bits of entanglement between the boxes in `set`, a mask, and all the others. */
export function shared(t, set) {
  const rows = [];
  for (let i = 0; i < 9; i++) {
    let v = (t[i] & set) | ((t[9 + i] & set) << 9);
    for (const r of rows) v = Math.min(v, v ^ r);
    if (v) rows.push(v);
  }
  return rows.length - bits(set);
}
/** What holds the entangled boxes together: `[a, b, alike]` for two that share something, with `alike` 1 if both are sure to be found the same, −1 for opposite, 0 if neither. */
export function links(t) {
  const it = reduced(t);
  const own = BOXES.map((a) => shared(t, 1 << a));
  const out = [];
  for (const a of BOXES) for (let b = a + 1; b < 9; b++) {
    if (own[a] && own[b] && own[a] + own[b] > shared(t, (1 << a) | (1 << b))) out.push([a, b, certain(it, 0, (1 << a) | (1 << b))]);
  }
  // Boxes can be entangled as a group with nothing between any two of them. Those that belong together are then joined in a chain.
  const group = [...BOXES];
  const join = (a, b) => {
    const [g, h] = [group[a], group[b]];
    group.forEach((v, i) => v === h && (group[i] = g));
  };
  out.forEach(([a, b]) => join(a, b));
  for (let size = 2; size <= 9; size++) {
    for (let set = 1; set <= ALL; set++) {
      if (bits(set) !== size) continue;
      const its = BOXES.filter((a) => (set >> a) & 1);
      if (its.some((a) => !own[a]) || new Set(its.map((a) => group[a])).size < 2 || shared(t, set) || splits(t, set)) continue;
      for (let i = 1; i < its.length; i++) if (group[its[i]] !== group[its[i - 1]]) {
        out.push([its[i - 1], its[i], 0]);
        join(its[i - 1], its[i]);
      }
    }
  }
  return out;
}
/** Whether a set of boxes that shares nothing with the others falls into two that share nothing with each other. */
function splits(t, set) {
  for (let part = (set - 1) & set; part; part = (part - 1) & set) if (!shared(t, part)) return true;
  return false;
}
/** Box `a` is found up, or down with `out` 1. For a box that is certain only what it has to be will do. */
export function collapse(t, a, out) {
  const next = t.slice();
  let p = -1;
  for (let i = 0; i < 9; i++) {
    if (!((next[i] >> a) & 1)) continue;
    if (p < 0) p = i;
    else multiply(next, i, p);
  }
  if (p < 0) return next;
  [next[p], next[9 + p], next[18 + p]] = [0, 1 << a, out];
  return next;
}
/**
 * What is found if every box is measured now: 2ⁿ boards, all as likely. `base` is one of them, a bit for each box that is down, and the
 * others come from it by any of the n `ways` added in.
 */
export function boards(t) {
  const it = t.slice();
  let r = 0;
  for (let b = 0; b < 9; b++) {
    let p = r;
    while (p < 9 && !((it[p] >> b) & 1)) p++;
    if (p === 9) continue;
    exchange(it, p, r);
    for (let i = r + 1; i < 9; i++) if ((it[i] >> b) & 1) multiply(it, i, r);
    r++;
  }
  const pivots = [];
  for (let b = 0, k = r; b < 9 && k < 9; b++) {
    let p = k;
    while (p < 9 && !((it[9 + p] >> b) & 1)) p++;
    if (p === 9) continue;
    exchange(it, p, k);
    for (let i = r; i < 9; i++) if (i !== k && (it[9 + i] >> b) & 1) {
      it[9 + i] ^= it[9 + k];
      it[18 + i] ^= it[18 + k];
    }
    pivots.push(b);
    k++;
  }
  return { base: pivots.reduce((m, b, i) => m | (it[18 + r + i] << b), 0), ways: it.slice(0, r) };
}

// --- the board ----------------------------------------------------------------------------------------------------------------------------
const MASKS = LINES.map((l) => l.reduce((m, s) => m | (1 << s), 0));
/** 1 if a full board has more lines of crosses, −1 for noughts, 0 if neither: for each of the 512, by its boxes that are down. */
export const LEAD = Int8Array.from({ length: 512 }, (_, down) => Math.sign(MASKS.reduce((n, l) => n + ((down & l) === 0) - ((down & l) === l), 0)));

/** A board to start from: every spin along +x, −x, +y or −y, by chance. */
export const start = (random, turn = 0) => fresh(spins(BOXES.map(() => [1 + Math.floor(2 * random()), random() < 0.5 ? 1 : -1])), turn);
/**
 * `locked` and `down` are masks of the boxes that are measured and of those found down. `count` is how many gates each box has had, a CNOT's
 * control not counted, and `last` the box that the last move was on. Crosses are 0 and noughts 1, in `turn` and in `used`, the measuring gates played.
 */
export const fresh = (t, turn = 0) => ({ t, locked: 0, down: 0, count: Array(9).fill(0), last: -1, turn, used: [0, 0] });

/** The rules of the two levels. `closes`: a box is measured by itself after so many gates. `meters`: measuring gates for each side. `back`: one may play straight on the box just played on. */
export const RULES = {
  free: { closes: Infinity, meters: Infinity, back: false },
  two: { closes: 2, meters: 1, back: true },
};
/** Who has a line of locked boxes: 1 for crosses, −1 for noughts, 0 for nobody. If both do, as can happen when all are measured at once, the one with more. */
export function winner({ locked, down }) {
  let n = 0;
  for (const l of MASKS) if ((locked & l) === l) n += ((down & l) === 0) - ((down & l) === l);
  return Math.sign(n);
}
/** The lines of locked boxes that are all alike. */
export const lines = ({ locked, down }) => LINES.filter((_, i) => (locked & MASKS[i]) === MASKS[i] && ((down & MASKS[i]) === 0 || (down & MASKS[i]) === MASKS[i]));
export const over = (position) => position.locked === ALL || winner(position) !== 0;

/** Whether the box can be measured or have a gate put on it now. The last open box always can, or the game would be stuck. */
export const open = ({ locked, last }, rules, a) => a >= 0 && a < 9 && !((locked >> a) & 1) && (rules.back || last !== a || (locked | (1 << a)) === ALL);
/** Whether `{ gate, a, b }` is a move. `a` is the box it is on, or for a CNOT the one that decides, and `b` the one that this flips. */
export function allowed(position, rules, { gate: name, a, b }) {
  if (!GATES[name]) return false;
  if (name === "measure") return open(position, rules, a) && position.used[position.turn] < rules.meters;
  if (name !== "cnot") return open(position, rules, a);
  return a !== b && a >= 0 && a < 9 && !((position.locked >> a) & 1) && open(position, rules, b);
}
export function moves(position, rules) {
  const out = [];
  for (const name of NAMES) for (const a of BOXES) {
    if (name === "cnot") for (const b of BOXES) out.push({ gate: name, a, b });
    else out.push({ gate: name, a });
  }
  return out.filter((move) => allowed(position, rules, move));
}

/** What a move can lead to: `[[chance, position], …]`, one or two of them. */
export function leads(position, rules, { gate: name, a, b }) {
  const box = name === "cnot" ? b : a;
  const next = { ...position, count: position.count, last: box, turn: 1 - position.turn };
  if (name === "measure") next.used = position.used.map((n, i) => n + (i === position.turn));
  else {
    next.t = gate(position.t, name, a, b);
    next.count = position.count.map((n, i) => n + (i === box));
    if (next.count[box] < rules.closes) return [[1, next]];
  }
  const certainly = sure(next.t, box);
  return certainly ? [[1, lock(next, box, certainly < 0 ? 1 : 0)]] : [[0.5, lock(next, box, 0)], [0.5, lock(next, box, 1)]];
}
const lock = (position, a, out) => ({ ...position, t: collapse(position.t, a, out), locked: position.locked | (1 << a), down: position.down | (out << a) });
/** Every open box measured at once. `random` decides, one box after the other. */
export function all(position, random) {
  return BOXES.filter((a) => !((position.locked >> a) & 1)).reduce((it, a) => {
    const now = sure(it.t, a);
    return lock(it, a, now ? (now < 0 ? 1 : 0) : random() < 0.5 ? 0 : 1);
  }, position);
}

// --- what a position is worth, and who plays it ------------------------------------------------------------------------------------------------
/** The chances of crosses and of noughts to win if every open box were measured now. */
export function chances(position) {
  const now = winner(position);
  if (now) return now > 0 ? [1, 0] : [0, 1];
  const { base, ways } = boards(position.t);
  const [n, won] = [2 ** ways.length, [0, 0]];
  for (let i = 0, v = base; i < n; ) {
    const lead = LEAD[v];
    if (lead) won[lead > 0 ? 0 : 1]++;
    if (++i < n) v ^= ways[31 - Math.clz32(i & -i)];
  }
  return won.map((w) => w / n);
}
const margin = (position) => {
  const [x, o] = chances(position);
  return x - o;
};
const mean = new Map();
/** The mean over all ways to fill up the boxes that are not locked. */
function filled({ locked, down }) {
  const key = (locked << 9) | down;
  if (!mean.has(key)) {
    let [n, sum] = [0, 0];
    for (let rest = ALL & ~locked; ; rest = (rest - 1) & ALL & ~locked) {
      sum += LEAD[down | rest];
      n++;
      if (!rest) break;
    }
    mean.set(key, sum / n);
  }
  return mean.get(key);
}
const HELD = 0.3; // how much a player who looks ahead goes by the locked boxes alone. Without it, to lock a box that is sure looks like a wasted move
const guess = (position) => winner(position) || (1 - HELD) * margin(position) + HELD * filled(position);
/** The same text for two positions from which the game goes on in the same way. */
export const key = (position, rules) => [reduced(position.t).rows, position.locked, position.down, position.turn, rules.closes < Infinity ? position.count : "", rules.back ? "" : position.last, rules.meters < Infinity ? position.used : ""].join();

/** Worth to crosses, with `depth` more moves looked at, all collapses weighed by their chances. */
function worth(position, rules, depth, seen) {
  if (!depth || over(position)) return over(position) ? winner(position) : guess(position);
  const at = key(position, rules);
  if (seen.has(at)) return seen.get(at);
  const sign = position.turn ? -1 : 1;
  let best = -2;
  for (const move of moves(position, rules)) {
    let v = 0;
    for (const [p, next] of leads(position, rules, move)) v += p * worth(next, rules, depth - 1, seen);
    best = Math.max(best, sign * v);
    if (best >= 1) break;
  }
  seen.set(at, sign * best);
  return sign * best;
}
const pick = (list, random) => list[Math.floor(random() * list.length)];

/** Looks two moves ahead: its own and the answer. */
export function careful(position, rules, random) {
  const [seen, known, sign] = [new Map(), new Map(), position.turn ? -1 : 1];
  let [best, tops] = [-2, []];
  for (const move of moves(position, rules)) {
    const its = leads(position, rules, move);
    const same = its.map(([, next]) => key(next, rules)).join(" "); // many gates do the same to an arrow
    if (known.has(same)) continue;
    const v = sign * its.reduce((sum, [p, next]) => sum + p * worth(next, rules, 1, seen), 0);
    known.set(same, v);
    if (v > best + 1e-6) [best, tops] = [v, [move]];
    else if (v > best - 1e-6) tops.push(move);
  }
  return pick(tops, random);
}
/** Any move at all out of `from`: first one of the three kinds, so that the many ways to place a CNOT do not crowd out the others. */
export function careless(position, rules, random, from = moves(position, rules)) {
  const kinds = [[], [], []];
  for (const move of from) kinds[move.gate === "cnot" ? 1 : move.gate === "measure" ? 2 : 0].push(move);
  return pick(pick(kinds.filter((k) => k.length), random), random);
}
/**
 * Plays it as the ordinary game, with no thought for anything quantum and never a CNOT: turn a box to your own mark, lock it with the next move,
 * make a line, stop a line, else take the middle, then a corner.
 */
export function ordinary(position, rules, random) {
  const { t, locked, down, turn } = position;
  const sign = turn ? -1 : 1;
  const [mine, theirs] = turn ? [down, locked & ~down] : [locked & ~down, down];
  const would = (set, a) => MASKS.some((l) => (l >> a) & 1 && ((set | (1 << a)) & l) === l);
  const now = BOXES.map((a) => ((locked >> a) & 1 ? 0 : sign * sure(t, a)));
  let [best, tops] = [-9, []];
  const own = moves(position, rules).filter((move) => move.gate !== "cnot"); // never empty: where a CNOT can go, so can any gate on that box alone
  for (const move of own) {
    const { a } = move;
    const [win, stop, place] = [would(mine, a), would(theirs, a), a === 4 ? 0.3 : a % 2 ? 0.1 : 0.2];
    let v;
    if (move.gate === "measure") v = now[a] > 0 ? (win ? 100 : stop ? 30 : 20 + place) : now[a] < 0 ? -5 : win ? 12 : stop ? 11 : -1;
    else {
      if (now[a] > 0 || sign * sure(gate(t, move.gate, a), a) <= 0) continue;
      v = now[a] < 0 && stop ? 50 : win ? 15 : stop ? 14 : (now[a] < 0 ? 5 : 4) + place;
    }
    if (v > best) [best, tops] = [v, [move]];
    else if (v === best) tops.push(move);
  }
  return tops.length ? pick(tops, random) : careless(position, rules, random, own);
}
/** Whether a side would take an offer: a tie if it is no better than level, and everything measured if it is no worse. */
export const takes = (position, side, what) => {
  const ahead = (side ? -1 : 1) * margin(position);
  return what === "tie" ? ahead < 0.15 : ahead > -0.05;
};
