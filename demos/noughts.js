// Quantum noughts and crosses: every mark goes in two squares at once. Marks that share a square are entangled, and once they close a
// loop it has to settle one way or the other, which turns its marks into real ones. The rules, the state and the search for the best
// move are in noughts-rules.js. The game is Allan Goff's.

import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, SERIF, disc, percent, polyline } from "./kit/draw.js";
import { scale } from "./kit/effects.js";
import { canvas } from "./kit/pictures.js";
import { START, best, boards, free, kept, mover, odds, outcomes, path, place, score, settled } from "./parts/noughts-rules.js";

const { ceil, floor, hypot, max, min } = Math;
const clamp = (v) => min(max(v, 0), 1);
const ease = (v) => clamp(v) ** 2 * (3 - 2 * clamp(v));

/** Seconds: before a mark that is not yours, before a loop is settled for you, before play goes on after that, and after a show game. */
export const WAIT = { mark: 1, loop: 1.9, after: 1.9, over: 4.5 };
/** How often the computer puts a mark anywhere at all, and not where it is best. */
const SLIPS = { easy: 1, medium: 0.35, perfect: 0 };
/** The show game: pairs of squares, and which of the two ways a loop settles. It ends with a line for each side. */
export const SHOW = [[3, 5], [3, 8], [5, 6], [0, 2], [5, 8], 1, [1, 2], [0, 7], [1, 4], [4, 7], 0];

/** A game with its clock, in seconds. Until somebody plays, it shows a game of its own, over and over. */
export class Noughts {
  t = 0;
  constructor(params, { random }) {
    Object.assign(this, { random, params, show: true, round: 0 }); // `round` goes up with each new game and each step back
    this.#clear();
    this.#open();
  }
  #clear() {
    this.points = [0, 0];
  }
  #open() {
    this.past = [];
    this.#take({ position: START, fell: [] });
  }
  #take(state) {
    Object.assign(this, state, { since: 0 });
    const { marks } = this.position;
    this.score = score(marks);
    this.boards = boards(marks);
    this.odds = odds(marks);
  }
  #go(position, fell = []) {
    this.past.push({ position: this.position, fell: this.fell });
    this.#take({ position, fell });
    if (this.over && !this.show) this.#count(1);
  }
  #count(sign) {
    this.points = this.points.map((v, i) => v + sign * this.score.points[i]);
  }
  get over() {
    return this.score.over;
  }
  /** Who does the next thing: "hand", "computer", "chance", or "show" while nobody plays. */
  get next() {
    const { position: { marks, loop }, params: { rival, side, pick }, show } = this;
    if (this.over) return null;
    if (loop && pick === "chance") return "chance";
    if (show) return "show";
    return rival === "friend" || mover(marks.length) === (side === "crosses" ? 0 : 1) ? "hand" : "computer";
  }
  #wait() {
    const { next, position, fell } = this;
    if (next === null) return this.show ? WAIT.over : Infinity;
    if (next === "hand") return Infinity;
    return (this.show ? 1 : (this.params.pause ?? 1)) * (position.loop ? WAIT.loop : fell.length ? WAIT.after : WAIT.mark);
  }
  #act() {
    if (this.over) return this.#open();
    const { position, random, next, params: { pick, level, slips = 100 * SLIPS.medium } } = this;
    const any = (list) => list[floor(random() * list.length)];
    const chance = pick === "chance";
    if (position.loop) {
      if (next === "chance") return this.#settle(any([0, 1]));
      if (next === "show") return this.#settle(SHOW[this.past.length]);
      if (level !== "easy") return this.#settle(any(best(position, chance)));
      // It takes a line if it sees one, and otherwise does not mind.
      const sign = mover(position.marks.length) ? -1 : 1;
      const worth = outcomes(position).map(({ marks }) => sign * score(marks).points.reduce((x, o) => x - o));
      return this.#settle(any([0, 1].filter((i) => worth[i] === max(...worth))));
    }
    const open = free(position);
    const anywhere = () => {
      const a = any(open);
      return open.length === 1 ? [a, a] : [a, any(open.filter((s) => s !== a))];
    };
    const plan = SHOW[this.past.length];
    if (next === "show") this.#mark(...(Array.isArray(plan) && plan.every((s) => open.includes(s)) ? plan : anywhere()));
    else this.#mark(...(random() < (level === "medium" ? slips / 100 : SLIPS[level]) ? anywhere() : any(best(position, chance))));
  }
  #mark(a, b) {
    this.#go(place(this.position, a, b));
  }
  #settle(way) {
    const { marks } = this.position;
    const it = outcomes(this.position)[way];
    this.#go({ marks: it.marks, loop: null }, it.order.map((i) => ({ i, from: marks[i], to: it.marks[i][0] })));
  }
  // --- what a hand can do ---
  /** Clears the board for a game that somebody plays. */
  begin() {
    this.show = false;
    this.round++;
    this.#open();
  }
  mark(a, b) {
    if (this.show) this.begin();
    const open = free(this.position);
    if (this.next !== "hand" || this.position.loop || !open.includes(a) || !open.includes(b) || (a === b) !== (open.length === 1)) return;
    this.#mark(a, b);
  }
  /** Settles the loop so that the last mark is in the first of its squares, or with 1 in the second. */
  settle(way) {
    if (this.next === "hand" && this.position.loop) this.#settle(way);
  }
  /** Back to the last thing that a hand decided. */
  back() {
    if (this.show || !this.past.length) return;
    if (this.over) this.#count(-1);
    this.round++;
    do this.#take(this.past.pop()); while (this.past.length && this.next !== "hand");
  }
  advance(by) {
    this.t += by;
    for (let left = by; left > 1e-9;) {
      const go = min(left, max(this.#wait() - this.since, 0));
      this.since += go;
      left -= go;
      if (this.since >= this.#wait() - 1e-9) this.#act();
    }
  }
  set(params, changed) {
    this.params = params;
    // Points so far belong to who played whom, and by what rule. How well and how fast the computer plays can change on the way.
    if (changed.some((name) => !["level", "pause", "slips"].includes(name))) {
      this.#clear();
      if (this.show) this.#open();
      else this.begin();
    }
    return true;
  }
  frame() {
    const { position: { marks, loop }, past, fell, since, show, over, next, points, round } = this;
    const { lines, points: won } = this.score;
    const flat = Uint8Array.from(this.boards.flat());
    return {
      marks, loop, ways: loop && outcomes(this.position).map((it) => it.marks), boards: flat, count: this.boards.length, odds: this.odds,
      kept: kept(marks), lines, won, over, next, turn: mover(marks.length), show, round, since, fell, points,
      at: moment(round, past.length), back: !show && past.length > 0, spare: [flat],
    };
  }
}

// --- the picture --------------------------------------------------------------------------------------------------------------------------
/** Where things are: the board, a square of `size` at (x, y), and beside or below it the room for the boards that are possible. */
export function lay({ w, h, room, head = 0 }) {
  const edge = min(16, 0.04 * min(w, h) + 4);
  const [top, tall] = [head + edge, h - room - head - 2 * edge - (room ? 6 : 0)];
  const wide = w - 2 * edge;
  if (wide > 1.2 * tall) {
    const gap = 0.09 * tall;
    const size = min(tall, 0.56 * (wide - gap));
    const more = min(wide - gap - size, 1.15 * size);
    const x = (w - size - gap - more) / 2;
    const y = top + (tall - size) / 2;
    return { x, y, size, side: { x: x + size + gap, y, w: more, h: size } };
  }
  const size = min(wide, 0.64 * tall);
  const x = (w - size) / 2;
  return { x, y: top, size, side: { x: edge, y: top + size + 14, w: wide, h: tall - size - 14 } };
}
const HEADING = 26;
/** The boards in the room beside: `columns` of them, each `size` across, as large as they fit. */
export function rack({ x, y, w, h }, count, most = 0.46) {
  let [size, columns] = [0, 1];
  const gap = 0.24; // of a board, for the plus signs
  for (let n = 1; n <= count; n++) {
    const s = min(w / (n * (1 + gap)), (h - HEADING) / (ceil(count / n) * (1 + gap) - gap), most * max(w, h));
    if (s > size - 0.01) [size, columns] = [s, n]; // side by side where that makes them no smaller
  }
  const step = size * (1 + gap);
  return Array.from({ length: count }, (_, i) => ({ x: x + (i % columns) * step, y: y + HEADING + floor(i / columns) * step, size }));
}
const cell = ({ x, y, size }, s) => [x + ((s % 3) + 0.5) * (size / 3), y + (floor(s / 3) + 0.5) * (size / 3)];
/** Each move has a place of its own in every square: the first at the top left, the ninth at the bottom right. */
const slot = (board, s, i) => {
  const [x, y] = cell(board, s);
  const step = board.size / 10;
  return [x + ((i % 3) - 1) * step, y + (floor(i / 3) - 1) * step];
};

/** A cross for even moves and a nought for odd ones, `r` from its middle to its edge, with its number from 1. */
function mark(c, i, x, y, r, style, { width = 0.24 * r, number = r > 6 } = {}) {
  if (mover(i)) disc(c, x, y, r * 0.92, null, style, width);
  else {
    const d = 0.8 * r;
    c.beginPath(); // in one stroke, so that a faint cross is no brighter where its lines meet
    c.moveTo(x - d, y - d);
    c.lineTo(x + d, y + d);
    c.moveTo(x - d, y + d);
    c.lineTo(x + d, y - d);
    c.strokeStyle = style;
    c.lineWidth = width;
    c.stroke();
  }
  if (!number) return;
  c.font = `${max(0.72 * r, 8.5).toFixed(1)}px ${SANS}`;
  c.fillStyle = style;
  c.textAlign = "left";
  c.fillText(String(i + 1), x + 0.98 * r, y + 1.22 * r);
}
function grid(c, { x, y, size }, style, width) {
  for (const k of [1, 2]) {
    polyline(c, [[x + (k * size) / 3, y], [x + (k * size) / 3, y + size]], style, width);
    polyline(c, [[x, y + (k * size) / 3], [x + size, y + (k * size) / 3]], style, width);
  }
}
/** The thread between the two halves of a mark, from `r` outside the middle of one to as far from the other. */
function thread(c, [x, y], [u, v], r, style, width, reach = 1) {
  const n = 24;
  const bend = 0.14;
  const points = [];
  const off = r / hypot(u - x, v - y);
  for (let k = 0; k <= n * reach; k++) {
    const s = off + (1 - 2 * off) * (k / n);
    const side = 4 * bend * s * (1 - s);
    points.push([x + (u - x) * s - (v - y) * side, y + (v - y) * s + (u - x) * side]);
  }
  if (points.length > 1) polyline(c, points, style, width);
}

/** Which way of settling a loop keeps move `i` in square `s`. */
const wayOf = (ways, i, s) => ways.findIndex((marks) => marks[i][0] === s);
/** What lies under a point: a square, or while a loop waits, one of the ways to settle it. */
export function under({ x, y }, state) {
  const { frame: { loop, ways, marks } } = state;
  const at = lay(state);
  const [i, j] = [floor((3 * (x - at.x)) / at.size), floor((3 * (y - at.y)) / at.size)];
  const square = min(i, j) >= 0 && max(i, j) < 3 ? 3 * j + i : null;
  if (!loop) return square === null ? null : { square };
  const board = rack(at.side, 2).findIndex((b) => x >= b.x && x <= b.x + b.size && y >= b.y && y <= b.y + b.size);
  if (board >= 0) return { way: board };
  // On the board itself, the mark of the loop that is nearest is the one to stay.
  const here = loop.filter((k) => marks[k].includes(square));
  if (!here.length) return null;
  const far = (k) => hypot(...slot(at, square, k).map((v, q) => v - [x, y][q]));
  return { way: wayOf(ways, here.reduce((p, q) => (far(q) < far(p) ? q : p)), square) };
}
const same = (p, q) => p && q && p.square === q.square && p.way === q.way;
const playing = ({ next, loop }) => next === "hand" && !loop;

/** Names a turn. A first square that a hand has pressed belongs to one, and is forgotten when a new game or a step back ends it. */
const moment = (round, done) => `${round} ${done}`;
const held = ({ first }, frame) => (first && first.at === frame.at && free(frame).includes(first.square) ? first.square : null);

/** What a press on `it` does. */
function press(it, { frame, params, keep }, view) {
  const { loop, next, over, show, since } = frame;
  if (show || over) {
    if (!show && since < 1) return; // the press that ended the game may have been one of two
    view.act("begin");
    const starts = it?.square !== undefined && (params.rival === "friend" || params.side === "crosses");
    keep.first = starts ? { square: it.square, at: moment(frame.round + 1, 0) } : null;
  } else if (loop) {
    if (it?.way !== undefined && next === "hand") view.act("settle", it.way);
  } else if (next === "hand" && it?.square !== undefined) {
    const open = free(frame);
    if (!open.includes(it.square)) return;
    if (open.length === 1) view.act("mark", it.square, it.square);
    else {
      const first = held(keep, frame);
      if (first === null) {
        keep.first = { square: it.square, at: frame.at };
        return;
      }
      if (first !== it.square) view.act("mark", first, it.square);
    }
    keep.first = null;
  } else return;
  view.play();
}
const hand = {
  cursor: "pointer",
  scroll: true,
  down(p, state) {
    const { keep, frame } = state;
    keep.down = keep.at = under(p, state);
    // A drag from one square to another is a mark in both.
    if (keep.down?.square !== undefined && playing(frame) && !frame.over && free(frame).includes(keep.down.square)) keep.drag = keep.down.square;
    return true;
  },
  move(p, state) {
    state.keep.at = under(p, state);
    return true;
  },
  over(p, state) {
    const it = under(p, state);
    if (same(it, state.keep.at) || (!it && !state.keep.at)) return false;
    state.keep.at = it;
    return true;
  },
  up(p, state, view) {
    const { keep } = state;
    const it = under(p, state);
    const { down, drag } = keep;
    keep.down = keep.drag = null;
    if (same(it, down) || (!it && !down)) press(it, state, view);
    else if (drag !== null && drag !== undefined && it?.square !== undefined) {
      keep.first = { square: drag, at: state.frame.at };
      press(it, state, view);
    }
    if (p.touch) keep.at = null;
    return true;
  },
  cancel(p, { keep }) {
    keep.down = keep.drag = keep.at = null;
    return true;
  },
  leave(p, { keep }) {
    keep.at = null;
    return true;
  },
  keys: { " ": "Press the chosen square" },
  /** Arrow keys go from square to square, or from one way of settling to the other. Enter or the space bar presses, and Escape lets go. */
  key(key, state, view) {
    const { keep, frame: { loop } } = state;
    const step = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, -1], ArrowDown: [0, 1] }[key];
    if (step) {
      if (loop) keep.at = { way: keep.at?.way === undefined ? 0 : 1 - keep.at.way };
      else {
        const from = keep.at?.square ?? 4;
        const [i, j] = keep.at?.square === undefined ? [1, 1] : [(from % 3) + step[0], floor(from / 3) + step[1]];
        keep.at = { square: 3 * min(max(j, 0), 2) + min(max(i, 0), 2) };
      }
      return true;
    }
    if (key === "Escape") {
      keep.first = null;
      return true;
    }
    if (key !== "Enter" && key !== " ") return false;
    press(keep.at ?? null, state, view);
    return true;
  },
};

function draw(c, state) {
  const { frame, theme, keep } = state;
  const { marks, loop, ways, odds: share, fell, lines, since, over } = frame;
  const at = lay(state);
  const { size } = at;
  const [small, large] = [0.031 * size, 0.092 * size];
  const thin = max(1.25, size / 260);
  const mine = playing(frame);
  const open = over ? [] : free(frame);
  const first = !mine ? null : held(keep, frame) ?? (open.includes(keep.drag) ? keep.drag : null);
  const spot = mine && open.includes(keep.at?.square) ? keep.at.square : null;
  const way = loop && frame.next === "hand" ? keep.at?.way ?? null : null;

  // The square that a hand has taken, the one it is over, and those that would close a loop with the first.
  const box = (s, inset, style, dash = []) => {
    const [x, y] = cell(at, s);
    const d = size / 6 - inset;
    polyline(c, [[x - d, y - d], [x + d, y - d], [x + d, y + d], [x - d, y + d], [x - d, y - d]], style, thin, dash);
  };
  for (const [s, light] of [[spot, 0.07], [first, 0.14]]) {
    if (s === null) continue;
    const [x, y] = cell(at, s);
    c.fillStyle = theme.veil(light);
    c.fillRect(x - size / 6, y - size / 6, size / 3, size / 3);
  }
  if (first !== null) for (const s of open) if (s !== first && path(marks, first, s)) box(s, 0.03 * size, theme.soft, [4, 5]);
  grid(c, at, theme.rule, 1.4 * thin);

  // Threads first, so that they run under the marks.
  const lit = (i) => loop?.includes(i) || (spot !== null && first === null && marks[i].includes(spot));
  marks.forEach((pair, i) => {
    if (settled(pair)) return;
    const [p, q] = pair.map((s) => slot(at, s, i));
    const fresh = i === marks.length - 1 ? ease(since / 0.45) : 1;
    thread(c, p, q, 1.25 * small, lit(i) ? theme.veil(0.9) : theme.veil(0.3), lit(i) ? 1.5 * thin : thin, fresh);
  });
  marks.forEach((pair, i) => {
    const fall = fell.findIndex((it) => it.i === i);
    if (settled(pair)) {
      // Settling goes from mark to mark along the threads.
      const s = fall < 0 ? 1 : ease((since - 0.16 * fall) / 0.4);
      const end = cell(at, pair[0]);
      if (s < 1) {
        const { from, to } = fell[fall];
        const start = slot(at, to, i);
        const other = from[0] === to ? from[1] : from[0];
        thread(c, ...from.map((it) => slot(at, it, i)), 1.25 * small, theme.veil(0.9 * (1 - s)), 1.5 * thin);
        mark(c, i, ...slot(at, other, i), small, theme.veil(0.9 * (1 - s)));
        mark(c, i, start[0] + (end[0] - start[0]) * s, start[1] + (end[1] - start[1]) * s, small + (large - small) * s, theme.strong);
      } else mark(c, i, ...end, large, theme.strong, { width: 0.17 * large });
      return;
    }
    const p = share[i].first;
    pair.forEach((s, half) => {
      const stays = way === null || ways[way][i][0] === s || !settled(ways[way][i]);
      const light = stays ? 0.4 + 0.6 * (half ? 1 - p : p) : 0.18;
      mark(c, i, ...slot(at, s, i), small * (way !== null && stays && settled(ways[way][i]) ? 1.35 : 1), theme.veil(loop?.includes(i) && stays ? 1 : light));
    });
  });
  // The odds of the marks in the square under the pointer, where there is room to write them.
  if (spot !== null && first === null && size > 380) {
    c.font = `11px ${SANS}`;
    c.textAlign = "center";
    c.fillStyle = theme.ink;
    marks.forEach((pair, i) => {
      if (settled(pair) || !pair.includes(spot)) return;
      const [x, y] = slot(at, spot, i);
      const p = pair[0] === spot ? share[i].first : 1 - share[i].first;
      c.fillText(fraction(p, frame.count), x, y - small - 5);
    });
  }
  // The mark that is being made.
  if (first !== null || spot !== null) {
    const i = marks.length;
    const ends = open.length === 1 ? [spot] : [first, spot].filter((s, k, all) => s !== null && all.indexOf(s) === k);
    if (ends.length === 2) thread(c, ...ends.map((s) => slot(at, s, i)), 1.25 * small, theme.veil(0.5), thin);
    for (const s of ends) mark(c, i, ...slot(at, s, i), small, theme.veil(s === first ? 0.9 : 0.5));
  }
  const done = 0.16 * fell.length + 0.4;
  lines.forEach(({ squares }, k) => {
    const s = ease((since - done - 0.35 * k) / 0.45);
    if (!s) return;
    const [[x, y], [u, v]] = [cell(at, squares[0]), cell(at, squares[2])];
    const more = 0.12; // past the middles of the outer squares
    const [x0, y0, x1, y1] = [x - more * (u - x), y - more * (v - y), u + more * (u - x), v + more * (v - y)];
    polyline(c, [[x0, y0], [x0 + (x1 - x0) * s, y0 + (y1 - y0) * s]], theme.veil(k ? 0.55 : 0.85), (k ? 2.2 : 4) * thin);
  });
  aside(c, state, at.side, way);
}

/** Beside the board: the boards that it still can be, or the two that a loop can settle to. */
function aside(c, { frame, theme }, side, way) {
  const { marks, loop, ways, boards: all, count, next, turn, over, won } = frame;
  c.font = `14px ${SANS}`;
  c.textAlign = "left";
  c.fillStyle = theme.ink;
  const says = over
    ? won[0] && won[1] ? "Two lines at once" : won[0] || won[1] ? "Three in a row" : "Nobody has a line"
    : loop
      ? { hand: "Press the board to keep", chance: "Either, by chance", computer: "The computer will keep one", show: `${turn ? "Noughts" : "Crosses"} keep one` }[next]
      : marks.length ? (count === 1 ? "One board" : `The sum of ${count} boards`) : "An empty board";
  c.fillText(says, side.x, side.y + 13);
  if (loop) {
    rack(side, 2).forEach((b, k) => {
      const { x, y, size } = b;
      if (way === k) {
        c.fillStyle = theme.veil(0.14);
        c.fillRect(x, y, size, size);
      }
      c.strokeStyle = way === k ? theme.strong : theme.rule;
      c.lineWidth = way === k ? 2 : 1;
      c.strokeRect(x, y, size, size);
      grid(c, b, theme.line, 1);
      ways[k].forEach((pair, i) => {
        if (settled(pair)) mark(c, i, ...cell(b, pair[0]), 0.1 * size, loop.includes(i) ? theme.strong : theme.veil(0.7), { number: size > 100 });
        else for (const s of pair) mark(c, i, ...slot(b, s, i), 0.028 * size, theme.veil(0.55), { number: false, width: 1 });
      });
    });
    return;
  }
  if (!marks.length) return;
  if (over) {
    const r = min(0.09 * side.w, 0.07 * side.h, 30);
    c.font = `${(2.6 * r).toFixed(1)}px ${SERIF}`;
    won.forEach((v, i) => {
      const y = side.y + HEADING + 12 + (2 * i + 1) * 1.7 * r;
      mark(c, i, side.x + r, y, r, v ? theme.strong : theme.soft, { number: false, width: 0.2 * r });
      c.fillStyle = v ? theme.strong : theme.soft;
      c.fillText(points(v), side.x + 3.4 * r, y + 0.88 * r);
    });
    return;
  }
  const n = marks.length;
  rack(side, count, 0.34).forEach((b, k) => {
    grid(c, b, theme.line, 1);
    for (let i = 0; i < n; i++) {
      const sure = settled(marks[i]);
      mark(c, i, ...cell(b, all[k * n + i]), 0.11 * b.size, theme.veil(sure ? 0.45 : 1), { number: false, width: max(1, 0.028 * b.size) });
    }
    if (k === count - 1) return;
    const [x, y, d] = [b.x + 1.12 * b.size, b.y + b.size / 2, min(4, 0.05 * b.size)];
    polyline(c, [[x - d, y], [x + d, y]], theme.soft, 1);
    polyline(c, [[x, y - d], [x, y + d]], theme.soft, 1);
  });
}

/** How entangled each mark is with the others, in bits: a column for each move. */
function bars(c, { frame: { marks, odds: share }, theme, w, h }) {
  const base = h - 20;
  polyline(c, [[0, 4], [w, 4]], theme.line, 1, [3, 4]);
  polyline(c, [[0, base], [w, base]], theme.rule, 1);
  const step = w / 9;
  for (let i = 0; i < 9; i++) {
    const x = (i + 0.5) * step;
    const on = i < marks.length;
    mark(c, i, x, h - 8, 4.5, on ? theme.ink : theme.line, { number: false, width: 1.4 });
    if (!on) continue;
    const tall = share[i].bits * (base - 4);
    c.fillStyle = theme.bar;
    c.fillRect(x - 0.3 * step, base - tall, 0.6 * step, tall);
  }
}

// --- words --------------------------------------------------------------------------------------------------------------------------------
/** Points, which come in halves. */
export const points = (v) => (v % 1 ? `${floor(v) || ""}½` : String(v));
/** A share of `n` as a fraction in its lowest terms. */
export function fraction(p, n) {
  let [a, b] = [Math.round(p * n), n];
  for (let [u, v] = [a, b]; ; [u, v] = [v, u % v]) if (!v) return `${a / u}/${b / u}`;
}
const names = ({ show }, { rival, side }) => (show || rival === "friend" ? ["Crosses", "Noughts"] : side === "crosses" ? ["You", "The computer"] : ["The computer", "You"]);

function story(frame, params) {
  const { marks, loop, next, over, won, turn, show, count, fell } = frame;
  const who = names(frame, params);
  const does = (i, you, they) => `${who[i]} ${who[i] === "You" ? you : they}`;
  const plural = who[turn] === "Noughts" || who[turn] === "Crosses";
  const start = show ? "This is a show game: press the board to play. " : "";
  if (over) {
    const [x, o] = won;
    const again = show ? "" : " Press the board for the next game.";
    if (!x && !o) return `${start}The board is full and nobody has a line.${again}`;
    const first = x > o ? 0 : 1;
    const has = plural ? "have" : who[first] === "You" ? "have" : "has";
    if (x && o) return `${start}Both have a line at once. ${does(first, "had yours with the earlier mark, which is a point. The other line is worth half.", `${has} the one that was complete with the earlier mark, which is a point. The other line is worth half.`)}${again}`;
    return `${start}${who[first]} ${has} three in a row.${again}`;
  }
  if (loop) {
    const what = `The last mark closed a loop of ${loop.length}: where one of them is decides where all the others are.`;
    if (next === "chance") return `${start}${what} It is measured, and each of the two ways has a chance of one half.`;
    return `${start}${what} ${does(turn, "did not close it, so you choose which way it settles.", plural ? "did not close it, so they choose which way it settles." : "did not close it, so it chooses which way it settles.")}`;
  }
  if (next === "hand" && !marks.length) return `${params.rival === "friend" ? "Crosses start. " : ""}Press two squares, or drag from one to the other. The cross is then in both.`;
  const left = 9 - marks.filter(settled).length;
  if (next === "hand" && left === 1) return "Only one square is left, and it takes both halves of the last cross.";
  const turns = next === "hand"
    ? params.rival === "friend" ? `${who[turn]} are next.` : "It is your turn."
    : next === "computer" ? "The computer is about to move." : "";
  const now = fell.length
    ? `The loop has settled, and ${fell.length} marks are real.`
    : !marks.length ? "" : count === 1 ? "" : `The marks can still turn out in ${count} ways, and the state is all of them at once.`;
  return `${start}${[now, turns].filter(Boolean).join(" ")}`.trim() || "The board is empty.";
}

export default define({
  name: "noughts",
  title: "Quantum noughts and crosses",
  tab: "Noughts and crosses",
  shape: "full",
  kind: "games",
  line: "Each mark sits in two squares at once, until a loop of them has to settle.",
  thumb: { from: 1.6, to: 9.8, seconds: 8, width: 520 },
  params: {
    rival: choice("Play against", [["computer", "The computer"], ["friend", "Someone beside you"]], "computer"),
    level: choice("How the computer plays", [["easy", "Anyhow"], ["medium", "With slips"], ["perfect", "Perfectly"]], "medium", { when: ({ rival }) => rival === "computer" }),
    side: choice("You are", [["crosses", "Crosses, and start"], ["noughts", "Noughts"]], "crosses", { when: ({ rival }) => rival === "computer" }),
    pick: choice("A loop is settled by", [["player", "Who did not close it"], ["chance", "Chance, as in nature"]], "player"),
    slips: range("Marks that the computer puts anywhere", [0, 100, 5], 100 * SLIPS.medium, {
      advanced: true, text: (v) => `${Math.round(v)}%`, when: ({ rival, level }) => rival === "computer" && level === "medium", note: "The others go where they are best.",
    }),
    pause: range("Seconds before a mark that is not yours", [0.2, 3, 0.2], WAIT.mark, { advanced: true, text: (v) => v.toFixed(1), note: "The waits around a loop grow and shrink with it." }),
  },
  clock: { unit: "s", step: 0.5, most: 0.1, pace: () => 1 },
  still: 5.8,
  heavy: true, // the perfect player thinks for up to a second
  backends: ["js"], // none of its work is the library's
  simulate: (params, { random }) => new Noughts(params, { random }),
  readings: ({ count, odds: share, kept: runs, points: [crosses, noughts] }) => ({ boards: count, bits: share.at(-1)?.bits ?? 0, kept: runs, crosses, noughts }),
  again: { label: "New game", act: "begin", play: true },
  buttons: [{ label: "Take back", act: "back", off: ({ back }) => !back }],
  pictures: {
    stage: canvas(draw, {
      hand,
      hint: "Press two squares to make a mark.",
      label: "A board of three by three squares. Each move is a small cross or nought in two squares with a thread between them. Beside it are all the boards that it can still turn into. Press two squares to make a mark. When a loop has closed, press one of the two boards that are left. With the keyboard, arrow keys choose, Enter presses and Escape lets go of the first square.",
    }),
    chart: canvas(bars, { label: "How entangled each of the nine marks is with all the others, from 0 to 1 bit" }),
  },
  sound: {
    says: "Each square has a note of its own, rising from the top left to the bottom right. A new mark sounds in both of its squares at once. When a loop settles, each of its marks sounds once more, one after another, now with the one note of the square that it is in. A line of three ends in a chord.",
    hear: ({ frame }, { frame: was }) => {
      // A step back is silent. The first mark of a game that somebody starts on the show's board is not.
      if (frame.at === was.at || (frame.round !== was.round && !(was.show && !frame.show))) return [];
      const { marks, fell, lines } = frame;
      const last = marks.at(-1);
      const note = { seconds: 0.6, loud: 0.2 };
      const side = (s) => 0.6 * ((s % 3) - 1);
      const out = fell.length
        ? fell.map(({ to }, i) => ({ ...note, pitch: scale(to), side: side(to), after: 0.13 * i }))
        : last && (was.show !== frame.show || marks.length > was.marks.length) ? [...new Set(last)].map((s) => ({ ...note, pitch: scale(s), side: side(s) })) : [];
      return lines.length && !was.lines.length ? [...out, ...[262, 392, 523, 659].map((pitch) => ({ pitch, seconds: 1.4, loud: 0.13, after: 0.13 * fell.length + 0.2 }))] : out;
    },
  },
  words: [
    "Three real marks in a row win, as ever. But each mark you make goes in two squares, and small marks that share a square depend on each other: if one is there, the other is not.",
    STORY,
    "When marks close a loop, it has to settle, and only one thing is left to choose: which of two ways. Every mark that hangs on the loop settles with it. Once you have pressed a first square, a dashed frame shows where the second would close a loop.",
  ],
  tell: (frame, params) => {
    const { count, points: [crosses, noughts], odds: share, marks, kept: runs, show, loop } = frame;
    const who = names(frame, params);
    const last = share.at(-1)?.bits;
    return {
      story: story(frame, params),
      figure: [String(count), count === 1 ? "board is possible" : "boards are possible"],
      key: "Columns: how entangled each mark is with all the others. The dashed line is 1 bit, the most there can be.",
      rows: [
        [`${who[0]}, points`, show ? "–" : points(crosses)],
        [`${who[1]}, points`, show ? "–" : points(noughts)],
        ["The last mark", !marks.length ? "–" : loop ? "1 bit entangled" : last < 5e-3 ? "not entangled" : `${last.toFixed(2)} bits entangled`],
        ["Runs that a laboratory would keep", percent(runs)],
      ],
    };
  },
  notes: [
    ["Whose game it is", "Allan Goff invented it to show superposition without mathematics, and described it in the American Journal of Physics 74, 962 (2006). The rules here are his, down to the half point. The sum of boards, the figures and the computer's play were worked out for this page."],
    ["What is quantum mechanics", "A mark in squares a and $b$ is the state $(|a\\rangle + |b\\rangle)/\\sqrt{2}$. The boards beside the game are the terms of the whole state, all with the same amplitude, and the entanglement is computed from that. Two marks in the same two squares are a Bell pair. A longer loop is a GHZ state: two boards are left, each mark holds one bit of entanglement, and to see one mark is to know them all."],
    ["What is only the game's: the measurement", "In nature nothing makes a loop settle. It could stay in both ways for as long as nobody looks. And whoever looks cannot choose what to find: each way comes up half the time. In Goff's game the player who did not close the loop chooses. Set the loop to be settled by chance for the rule that nature has."],
    ["What is only the game's: no two in a square", "Marks that go to either of their squares at random would often meet. The game drops those terms and shares out what is left evenly. In a laboratory that means throwing runs away: a loop of $n$ marks survives in 2 of $2^n$. You can see that something was thrown away. A cross alone has odds of $1/2$ for each square, but once a nought shares one of them, $2/3$ for the other. No operation that only asks where the cross is, and moves the nought accordingly, can change the odds of the cross."],
    ["What the game cannot show", "Suppose that each mark sat in just one of its squares all along and nobody knew which. With the same runs thrown away, and loops settled by chance, the games would come out just the same. What tells the two apart is interference between the boards, or a Bell test, and no move in the game does either. So the state here is a true one, but the game never puts it to the proof."],
    ["Perfect play", "The computer goes through every way that a game can go on. By Goff's rule crosses can always get one point to a half, but only if they start in two opposite corners. After any other start best play ends level. If chance settles the loops, the best start is two corners on the same side, worth a lead of half a point on average."],
  ],
});
