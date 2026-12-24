// The rules of quantum noughts and crosses, the quantum state behind a position, and a search that plays it without a mistake.
// Allan Goff's rules: American Journal of Physics 74, 962 (2006). What draws and plays it is in noughts.js.

/** Rows, columns and diagonals. Squares count from 0, row by row. */
export const LINES = [[0, 1, 2], [3, 4, 5], [6, 7, 8], [0, 3, 6], [1, 4, 7], [2, 5, 8], [0, 4, 8], [2, 4, 6]];
/** Whose turn it is once `n` moves are made, and also who picks if the last of them closed a loop. Crosses are 0 and noughts 1. */
export const mover = (n) => n % 2;

/**
 * A position is `marks`, the two squares of each move in turn, the same square twice once it is settled, and `loop`: the numbers of the
 * moves in the loop that the last one closed, while it waits to be settled, or null. Moves are numbered from 0 here and from 1 on the board.
 */
export const START = Object.freeze({ marks: Object.freeze([]), loop: null });
export const settled = ([a, b]) => a === b;

/** The squares that a mark can still go to. */
export function free({ marks }) {
  const taken = new Set(marks.filter(settled).map(([a]) => a));
  return [0, 1, 2, 3, 4, 5, 6, 7, 8].filter((s) => !taken.has(s));
}

/** The moves that lead from square `a` to square `b` through squares they share, or null if none do. There is never more than one way. */
export function path(marks, a, b, used = []) {
  if (a === b) return [];
  for (let i = 0; i < marks.length; i++) {
    const [c, d] = marks[i];
    if (c === d || used.includes(i) || (a !== c && a !== d)) continue;
    const rest = path(marks, a === c ? d : c, b, [...used, i]);
    if (rest) return [i, ...rest];
  }
  return null;
}

/** The position after a mark in squares `a` and `b`. Only the last free square takes both halves of a mark. */
export function place(position, a, b) {
  const { marks, loop } = position;
  const open = free(position);
  if (loop || !open.includes(a) || !open.includes(b) || (a === b) !== (open.length === 1)) throw new RangeError(`no mark can go to ${a} and ${b}`);
  const way = a === b ? null : path(marks, a, b);
  return { marks: [...marks, [a, b]], loop: way && [...way, marks.length] };
}

/** Settles move `i` in `square`, and with it every mark that this pushes out of a square. `order` is how it ran through them. */
export function settle(marks, i, square) {
  const out = marks.slice();
  const order = [];
  for (const queue = [[i, square]]; queue.length;) {
    const [k, s] = queue.shift();
    if (settled(out[k])) continue;
    out[k] = [s, s];
    order.push(k);
    out.forEach(([a, b], j) => a !== b && (a === s || b === s) && queue.push([j, a === s ? b : a]));
  }
  return { marks: out, order };
}
/** The two ways to settle the loop that waits. */
export const outcomes = ({ marks }) => marks.at(-1).map((s) => settle(marks, marks.length - 1, s));

/**
 * The points of crosses and noughts, the lines that earned them, and whether the game is over. Only settled marks count. If both
 * have a line at once, the one that was complete with an earlier move is worth a point and the other half a point.
 */
export function score(marks) {
  const at = Array(9).fill(null);
  marks.forEach(([a, b], i) => a === b && (at[a] = i));
  const best = [null, null];
  for (const squares of LINES) {
    const moves = squares.map((s) => at[s]);
    if (moves.includes(null) || new Set(moves.map(mover)).size > 1) continue;
    const who = mover(moves[0]);
    const last = Math.max(...moves);
    if (!best[who] || last < best[who].last) best[who] = { who, squares, last };
  }
  const lines = best.filter(Boolean).sort((p, q) => p.last - q.last);
  const points = [0, 0];
  lines.forEach(({ who }, i) => (points[who] = i ? 0.5 : 1));
  return { points, lines, over: lines.length > 0 || !at.includes(null) };
}

// --- the state ------------------------------------------------------------------------------------------------------------------------
/**
 * Every board that the marks can still settle to: the square of each move, no two in the same one. A position's state is the sum of
 * them all with equal amplitudes. That is what is left of (|a⟩ + |b⟩)/√2 for each move once the terms with two marks in a square are gone.
 * There are at most 27.
 */
export function boards(marks) {
  return marks.reduce((all, mark) => all.flatMap((board) => [...new Set(mark)].filter((s) => !board.includes(s)).map((s) => [...board, s])), [[]]);
}

/** For each move the odds that it is in its first square, and how entangled it is with all the others, in bits. */
export function odds(marks) {
  const all = boards(marks);
  const known = new Set(all.map(String));
  return marks.map(([a, b], i) => {
    if (a === b) return { first: 1, bits: 0 };
    const here = all.filter((board) => board[i] === a);
    // The mark's own state is [[p, c], [c, 1 − p]]: c counts the boards that stay possible when this mark alone changes places.
    const p = here.length / all.length;
    const c = here.filter((board) => known.has(String(board.map((s, j) => (j === i ? b : s))))).length / all.length;
    const r = Math.hypot(2 * p - 1, 2 * c);
    return { first: p, bits: [(1 + r) / 2, (1 - r) / 2].reduce((s, v) => (v > 1e-12 ? s - v * Math.log2(v) : s), 0) };
  });
}

/** Of runs in which every mark goes to either of its squares at random, the share that never puts two in one: what a laboratory would keep. */
export const kept = (marks) => boards(marks).length / 2 ** marks.filter((m) => !settled(m)).length;

// --- perfect play -----------------------------------------------------------------------------------------------------------------------
// Pairs of squares, a ≤ b, have numbers from 0 to 44. A position is then a number in base 46 with a digit for each move, which a
// double holds exactly, and of the eight ways to turn and flip the board the least one stands for all.
const PAIR = Array.from({ length: 9 }, () => new Uint8Array(9));
const PAIRS = [];
for (let a = 0; a < 9; a++) for (let b = a; b < 9; b++) PAIR[a][b] = PAIR[b][a] = PAIRS.push([a, b]) - 1;
export const TURNS = Array.from({ length: 8 }, (_, s) => Array.from({ length: 9 }, (_, i) => {
  let [r, c] = [Math.floor(i / 3), i % 3];
  if (s & 4) [r, c] = [c, r];
  if (s & 1) r = 2 - r;
  if (s & 2) c = 2 - c;
  return 3 * r + c;
}));
const DIGIT = Float64Array.from({ length: 8 * 9 * 81 }, (_, q) => {
  const [turn, i, a, b] = [Math.floor(q / 729), Math.floor(q / 81) % 9, Math.floor(q / 9) % 9, q % 9];
  return (PAIR[TURNS[turn][a]][TURNS[turn][b]] + 1) * 46 ** i;
});
const MASKS = LINES.map((l) => l.reduce((m, s) => m | (1 << s), 0));

/**
 * Searches every way that a game can go on. A value is the points of crosses less those of noughts, with best play from both.
 * With `chance` a loop settles either way with odds of one half, and a value is an average.
 */
export class Search {
  #known = new Map();
  #a = Array.from({ length: 10 }, () => new Uint8Array(9)); // the squares of each move, for each depth
  #b = Array.from({ length: 10 }, () => new Uint8Array(9));
  constructor({ chance = false } = {}) {
    this.chance = chance;
  }
  /** What a position is worth. */
  value({ marks, loop }, low = -1, high = 1) {
    if (score(marks).over) return score(marks).points.reduce((x, o) => x - o);
    const [a, b] = [this.#a[marks.length], this.#b[marks.length]];
    marks.forEach(([p, q], i) => ([a[i], b[i]] = [p, q]));
    return loop ? this.#settle(marks.length, a[marks.length - 1], b[marks.length - 1], low, high) : this.#turn(marks.length, low, high);
  }
  /** All the moves, or ways to settle, that are worth the most to whoever has to choose: pairs of squares, or 0 and 1. */
  best(position) {
    const { marks, loop } = position;
    const sign = mover(marks.length) ? -1 : 1;
    const open = free(position);
    const options = loop
      ? outcomes(position).map(({ marks: next }, i) => [i, { marks: next, loop: null }])
      : open.length === 1 ? [[[open[0], open[0]], place(position, open[0], open[0])]]
        : open.flatMap((a) => open.filter((b) => b > a).map((b) => [[a, b], place(position, a, b)]));
    const top = loop ? Math.max(...options.map(([, next]) => sign * this.value(next))) : sign * this.value(position);
    // Whether a move is as good as the best takes less work to find out than what it is worth.
    const least = top - 1 / 1024;
    return options.filter(([, next]) => (sign > 0 ? this.value(next, least, top) >= top : -this.value(next, -top, -least) >= top)).map(([it]) => it);
  }
  /** The least of the eight numbers of a position. */
  #key(n) {
    const [a, b] = [this.#a[n], this.#b[n]];
    let key = Infinity;
    for (let turn = 0; turn < 8; turn++) {
      let k = 0;
      for (let i = 0, q = 729 * turn; i < n; i++, q += 81) k += DIGIT[q + 9 * a[i] + b[i]];
      if (k < key) key = k;
    }
    return key;
  }
  /** Worth with `n` moves made and nothing waiting to settle, exact between `low` and `high`, and otherwise a bound on the right side. */
  #turn(n, low, high) {
    const key = this.#key(n);
    const seen = this.#known.get(key);
    let [least, most] = seen ?? [-1, 1];
    if (least >= high || least === most) return least;
    if (most <= low) return most;
    const [from, to] = [low = Math.max(low, least), high = Math.min(high, most)];
    const crosses = mover(n) === 0;
    const [a, b, group] = [this.#a[n], this.#b[n], [0, 1, 2, 3, 4, 5, 6, 7, 8]];
    let full = 0;
    for (let i = 0; i < n; i++) {
      if (a[i] === b[i]) full |= 1 << a[i];
      else {
        const [g, h] = [group[a[i]], group[b[i]]];
        for (let s = 0; s < 9; s++) if (group[s] === g) group[s] = h;
      }
    }
    let value = crosses ? -Infinity : Infinity;
    const last = 31 - Math.clz32(511 & ~full);
    if (full === (511 & ~(1 << last))) value = this.#put(n, last, last, false, low, high);
    // Loops first: they leave the least to look at.
    else search: for (const closes of [true, false]) {
      for (let p = 0; p < 9; p++) {
        if (full & (1 << p)) continue;
        for (let q = p + 1; q < 9; q++) {
          if (full & (1 << q) || (group[p] === group[q]) !== closes) continue;
          const v = this.#put(n, p, q, closes, low, high);
          if (crosses) {
            if (v > value) value = v;
            if (v > low) low = v;
          } else {
            if (v < value) value = v;
            if (v < high) high = v;
          }
          if (low >= high) break search;
        }
      }
    }
    if (value <= from) most = Math.min(most, value);
    else if (value >= to) least = Math.max(least, value);
    else least = most = value;
    this.#known.set(key, [least, most]);
    return value;
  }
  #put(n, p, q, closes, low, high) {
    const [a, b] = [this.#a[n + 1], this.#b[n + 1]];
    a.set(this.#a[n]);
    b.set(this.#b[n]);
    [a[n], b[n]] = [p, q];
    if (p === q) return this.#points(n + 1) ?? 0;
    return closes ? this.#settle(n + 1, p, q, low, high) : this.#turn(n + 1, low, high);
  }
  /** Worth once the last move has closed a loop between `p` and `q`. */
  #settle(n, p, q, low, high) {
    const [a, b] = [this.#a[n].slice(), this.#b[n].slice()];
    const one = (square, low, high) => {
      this.#a[n].set(a);
      this.#b[n].set(b);
      this.#push(n, n - 1, square);
      return this.#points(n) ?? this.#turn(n, low, high);
    };
    let value;
    if (this.chance) {
      // The other half is worth between −1 and 1, which says how closely this one has to be known.
      const first = one(p, 2 * low - 1, 2 * high + 1);
      if (first + 1 <= 2 * low) value = (first + 1) / 2;
      else if (first - 1 >= 2 * high) value = (first - 1) / 2;
      else value = (first + one(q, 2 * low - first, 2 * high - first)) / 2;
    } else if (mover(n) === 0) {
      value = one(p, low, high);
      if (value < high) value = Math.max(value, one(q, Math.max(low, value), high));
    } else {
      value = one(p, low, high);
      if (value > low) value = Math.min(value, one(q, low, Math.min(high, value)));
    }
    this.#a[n].set(a);
    this.#b[n].set(b);
    return value;
  }
  #push(n, i, square) {
    const [a, b] = [this.#a[n], this.#b[n]];
    if (a[i] === b[i]) return;
    a[i] = b[i] = square;
    for (let j = 0; j < n; j++) {
      if (a[j] === b[j]) continue;
      if (a[j] === square) this.#push(n, j, b[j]);
      else if (b[j] === square) this.#push(n, j, a[j]);
    }
  }
  /** Points of crosses less those of noughts, or null while there is no line and a square is free. */
  #points(n) {
    const [a, b] = [this.#a[n], this.#b[n]];
    const masks = [0, 0];
    for (let i = 0; i < n; i++) if (a[i] === b[i]) masks[i % 2] |= 1 << a[i];
    let [x, o] = [Infinity, Infinity];
    for (const line of MASKS) {
      const mine = (masks[0] & line) === line ? 0 : (masks[1] & line) === line ? 1 : -1;
      if (mine < 0) continue;
      let last = 0;
      for (let i = mine; i < n; i += 2) if (a[i] === b[i] && line & (1 << a[i])) last = i;
      if (mine) o = Math.min(o, last);
      else x = Math.min(x, last);
    }
    if (x < Infinity && o < Infinity) return x < o ? 0.5 : -0.5;
    return x < Infinity ? 1 : o < Infinity ? -1 : (masks[0] | masks[1]) === 511 ? 0 : null;
  }
}

/** What `Search.best` gives for the first two moves, which take it seconds: by who settles a loop, then by the first mark. */
export const BOOK = {
  player: {
    "": [[0, 8], [2, 6]],
    "0,1": [[0, 2], [0, 4], [2, 4], [2, 8], [4, 8]],
    "0,2": [[1, 4]],
    "0,4": [[0, 2], [0, 4], [0, 6]],
    "0,5": [[0, 2], [1, 4], [2, 3], [2, 4], [2, 8], [3, 4], [4, 7], [4, 8], [6, 8]],
    "0,8": [[0, 2], [0, 4], [0, 6], [2, 4], [2, 6], [2, 8], [4, 6], [4, 8], [6, 8]],
    "1,3": [[0, 2], [0, 4], [0, 6], [0, 8], [1, 7], [2, 4], [2, 5], [2, 6], [2, 7], [2, 8], [3, 5], [4, 5], [4, 6], [4, 7], [4, 8], [5, 6], [6, 7], [6, 8]],
    "1,4": [[0, 8], [2, 6], [4, 7], [6, 8]],
    "1,7": [[0, 1], [0, 2], [0, 4], [0, 6], [0, 7], [0, 8], [1, 2], [1, 4], [1, 6], [1, 7], [1, 8], [2, 4], [2, 6], [2, 7], [2, 8], [3, 4], [4, 5], [4, 6], [4, 7], [4, 8], [6, 7], [6, 8], [7, 8]],
  },
  chance: {
    "": [[0, 2], [0, 6], [2, 8], [6, 8]],
    "0,1": [[4, 6]],
    "0,2": [[0, 1], [0, 2], [0, 4], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [1, 7], [1, 8], [2, 4], [3, 4], [4, 5], [4, 7], [6, 8]],
    "0,4": [[0, 4], [0, 8]],
    "0,5": [[0, 6]],
    "0,8": [[0, 8], [2, 6]],
    "1,3": [[2, 4], [2, 8], [4, 6], [6, 8]],
    "1,4": [[6, 8]],
    "1,7": [[0, 4], [2, 4], [4, 6], [4, 8]],
  },
};
const known = {};
/** All the best moves in a position, or ways to settle its loop. Where chance settles loops, the best on average. */
export function best(position, chance = false) {
  const { marks } = position;
  const book = BOOK[chance ? "chance" : "player"];
  if (!marks.length) return book[""];
  if (marks.length === 1) {
    for (const turn of TURNS) {
      const found = book[marks[0].map((s) => turn[s]).sort()];
      if (found) return found.map((pair) => pair.map((s) => turn.indexOf(s)));
    }
  }
  return (known[chance] ??= new Search({ chance })).best(position);
}
