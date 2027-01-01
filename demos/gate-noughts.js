// Noughts and crosses with gates: nine boxes hold a spin each, and a move is a quantum gate on one, a CNOT between two, or a measurement
// that locks one for good. The state, the rules and the computer's play are in parts/gate-rules.js.

import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, SERIF, disc, percent, polyline } from "./kit/draw.js";
import { scale } from "./kit/effects.js";
import { canvas } from "./kit/pictures.js";
import { GATES, NAMES, RULES, all, allowed, arrows, careful, careless, chances, fresh, gate, key, leads, lines, links, open, ordinary, over, spins, start, takes, winner } from "./parts/gate-rules.js";
import { SIX, SpinBall, vector } from "./parts/spin-ball.js";

const { cos, floor, hypot, max, min, sin } = Math;
const clamp = (v) => min(max(v, 0), 1);
const ease = (v) => clamp(v) ** 2 * (3 - 2 * clamp(v));

/** Seconds: before a move that is not yours, before an offer is answered, and after a show game. */
export const WAIT = { move: 1, offer: 1.2, over: 4.5 };
const SLIPS = { slips: 0.3, careful: 0 };
const [px, mx, py, my] = [[1, 1], [1, -1], [2, 1], [2, -1]];
/** The show games, one for each level: the arrows at the start, then `[gate, box, box that a CNOT flips]`, with `out` 1 where a box is found down by chance. */
export const SHOW = {
  free: {
    start: [mx, py, py, px, px, py, py, px, py],
    moves: [["h", 4], ["xm", 2], ["measure", 4], ["xm", 6], ["cnot", 3, 1], ["h", 0], ["x", 2], ["measure", 6], ["x", 0], ["xm", 8], ["h", 7], ["x", 0], ["x", 8], ["measure", 0],
      ["xp", 3], ["cnot", 5, 7], ["cnot", 1, 3], ["x", 2], ["measure", 3], ["cnot", 5, 8], ["measure", 5]],
    out: [],
  },
  two: {
    start: [py, px, my, mx, mx, my, py, mx, my],
    moves: [["cnot", 2, 6], ["ym", 3], ["x", 3], ["xp", 5], ["x", 5], ["cnot", 4, 8], ["measure", 4], ["xm", 8], ["cnot", 2, 0], ["z", 2], ["yp", 0]],
    out: [6, 10],
  },
};

/** A game with its clock, in seconds. Until somebody plays, it shows a game of its own, over and over. */
export class GateNoughts {
  t = 0;
  constructor(params, { random }) {
    Object.assign(this, { random, params, show: true, round: 0 }); // `round` goes up with each new game and each step back
    this.#clear();
    this.#open();
  }
  get rules() {
    const { rules, straight, closes, meters } = this.params;
    return rules === "two" ? { closes: closes ?? 2, meters: meters ?? 1, back: true } : { ...RULES.free, back: straight === "yes" };
  }
  #clear() {
    this.points = [0, 0];
    this.games = 0;
  }
  #open() {
    const { starts } = this.params;
    this.past = [];
    const first = this.show ? 0 : starts === "turns" ? this.games % 2 : starts === "noughts" ? 1 : 0;
    this.#take({ position: this.show ? fresh(spins(SHOW[this.params.rules].start)) : start(this.random, first), last: null, stacks: Array.from({ length: 9 }, () => []), offer: null, said: null, result: null });
  }
  #take(state) {
    Object.assign(this, state, { since: 0 });
    this.arrows = arrows(this.position.t);
    this.links = links(this.position.t);
    this.odds = chances(this.position);
  }
  /** The position and all that belongs to it, to come back to. */
  get #now() {
    const { position, last, stacks, offer, said, result, odds } = this;
    return { position, last, stacks, offer, said, result, odds };
  }
  #go(more) {
    this.past.push(this.#now);
    this.#take({ offer: null, said: null, ...more });
    if (this.over && !this.show) this.#count(1);
  }
  #count(sign) {
    const { winner: won } = this;
    this.games += sign;
    this.points = this.points.map((v, i) => v + sign * (won ? (won > 0) === (i === 0) : 0.5));
  }
  get winner() {
    return winner(this.position);
  }
  get over() {
    return Boolean(this.result) || over(this.position);
  }
  #hand(side) {
    const { rival, side: own } = this.params;
    return rival === "friend" || side === (own === "crosses" ? 0 : 1);
  }
  /** Who does the next thing: "hand", "computer", or "show" while nobody plays. An offer is for the other side to answer. */
  get next() {
    if (this.over) return null;
    if (this.show) return "show";
    return this.#hand(this.offer ? 1 - this.offer.by : this.position.turn) ? "hand" : "computer";
  }
  #wait() {
    const { next } = this;
    if (next === null) return this.show ? WAIT.over : Infinity;
    if (next === "hand") return Infinity;
    return next === "show" ? WAIT.move : (this.params.pause ?? 1) * (this.offer ? WAIT.offer : WAIT.move);
  }
  #act() {
    if (this.over) return this.#open();
    const { position, random, rules, next, offer, params: { level, slips = 100 * SLIPS.slips } } = this;
    if (next === "show") {
      const [name, a, b] = SHOW[this.params.rules].moves[this.past.length] ?? [];
      const move = { gate: name, a, b };
      // The script goes by the usual rules. Where others are set and forbid its move, a careful player goes on.
      return this.#move(name && allowed(position, rules, move) ? move : careful(position, rules, random), SHOW[this.params.rules].out);
    }
    if (offer) return this.answer(takes(position, 1 - offer.by, offer.what), true);
    // Round in circles: it offers a tie, as people do, but not twice in ten moves.
    const at = key(position, rules);
    const again = this.past.filter((it) => key(it.position, rules) === at).length;
    if (again >= 2 && rules.closes === Infinity && !this.past.slice(-10).some((it) => it.offer) && takes(position, position.turn, "tie")) return this.#go({ offer: { what: "tie", by: position.turn } });
    const slip = level === "any" ? 1 : level === "slips" ? slips / 100 : 0;
    this.#move(level === "ordinary" ? ordinary(position, rules, random) : random() < slip ? careless(position, rules, random) : careful(position, rules, random));
  }
  #move(move, out = null) {
    const { position, rules, random, stacks } = this;
    const { gate: name, a, b } = move;
    const its = leads(position, rules, move);
    const box = name === "cnot" ? b : a;
    const drawn = its.length === 1 ? 0 : out ? Number(out.includes(this.past.length)) : random() < 0.5 ? 0 : 1;
    const next = its[drawn][1];
    const fell = next.locked !== position.locked ? { box, down: (next.down >> box) & 1, sure: its.length === 1 } : null;
    this.#go({
      position: next, last: { ...move, by: position.turn, was: this.arrows, fell, linked: Boolean(this.links.find((l) => l[0] === box || l[1] === box)) },
      stacks: name === "measure" ? stacks : stacks.map((its, i) => (i === box ? [...its, name === "cnot" ? "⊕" : GATES[name].label] : i === a && name === "cnot" ? [...its, "●"] : its)),
    });
  }
  // --- what a hand can do ---
  /** Clears the board for a game that somebody plays. */
  begin() {
    this.show = false;
    this.round++;
    this.#open();
  }
  play(move) {
    if (this.show) return this.begin();
    if (this.next === "hand" && !this.offer && allowed(this.position, this.rules, move)) this.#move(move);
  }
  /** Offers the other side a tie, or to measure all boxes at once ("all"). */
  suggest(what) {
    const { next, offer, position, rules } = this;
    if (this.show || next !== "hand" || offer || rules.closes < Infinity || !["tie", "all"].includes(what)) return;
    this.#go({ offer: { what, by: position.turn } });
  }
  tie() {
    this.suggest("tie");
  }
  whole() {
    this.suggest("all");
  }
  agree() {
    this.answer(true);
  }
  refuse() {
    this.answer(false);
  }
  answer(yes, own = false) {
    const { offer, position, random } = this;
    if (!offer || (!own && this.next !== "hand")) return;
    if (!yes) return this.#go({ said: { what: offer.what, by: 1 - offer.by } });
    if (offer.what === "tie") return this.#go({ result: "tie" });
    const next = all(position, random);
    this.#go({ position: next, result: "all", last: { gate: "all", by: offer.by, was: this.arrows, fell: null } });
  }
  /** Back to the last thing that a hand decided. */
  back() {
    if (this.show || !this.past.length) return;
    if (this.over) this.#count(-1);
    this.round++;
    do this.#take(this.past.pop()); while (this.past.length && (this.next !== "hand" || this.offer));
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
    // Points so far belong to who played whom, and by what rules. How well and how fast the computer plays can change on the way.
    if (changed.some((name) => !["level", "pause", "slips", "preview", "names"].includes(name))) {
      this.#clear();
      if (this.show) this.#open();
      else this.begin();
    }
    return true;
  }
  frame() {
    const { position, past, last, stacks, offer, said, result, since, show, next, points, round, games, odds, rules } = this;
    const { t, locked, down, count, turn, used, last: box } = position;
    const history = Float64Array.from([...past.map((it) => it.odds), odds].flat()); // for crosses and for noughts, after each move
    return {
      t, locked, down, count, turn, used, last: box, // a position, as the rules take it
      arrows: this.arrows, links: this.links, stacks, move: last, offer, said, result, since, show, next, points, round, games, odds,
      closes: rules.closes === Infinity ? 0 : rules.closes, meters: rules.meters === Infinity ? null : rules.meters, straight: rules.back,
      over: this.over, won: this.winner, lines: lines(position), entangled: this.arrows.filter((v, a) => !v && !((locked >> a) & 1)).length,
      history, moves: past.filter((it, i) => (past[i + 1] ?? this).position !== it.position).length,
      at: moment(round, past.length), back: !show && past.length > 0, spare: [history],
    };
  }
}
const rulesOf = ({ closes, meters, straight }) => ({ closes: closes || Infinity, meters: meters ?? Infinity, back: straight });
const moment = (round, done) => `${round} ${done}`;

// --- the picture --------------------------------------------------------------------------------------------------------------------------
/** Where things are: the board, a square of `size` at (x, y), and beside or below it the gates, with a strip of words under them. Where
 *  there is room below those, a large ball shows one box more closely. */
export function lay({ w, h, room, head = 0 }) {
  const edge = min(14, 0.03 * min(w, h) + 4);
  const [top, tall, wide] = [head + edge, h - room - head - 2 * edge - (room ? 4 : 0), w - 2 * edge];
  const says = min(46, 0.14 * tall);
  const gates = (x, y, tw, th, columns) => {
    const rows = NAMES.length / columns;
    const gap = min(6, 0.02 * tw);
    const [cw, ch] = [(tw - (columns - 1) * gap) / columns, min((th - says - rows * gap) / rows, 54)];
    return {
      cards: NAMES.map((name, i) => ({ name, x: x + (i % columns) * (cw + gap), y: y + floor(i / columns) * (ch + gap), w: cw, h: ch })),
      says: { x, y: y + rows * (ch + gap) + 4, w: tw, h: says },
    };
  };
  if (wide > 1.15 * tall) {
    const gap = 0.05 * tall;
    const size = min(tall, 0.62 * (wide - gap));
    const more = min(wide - gap - size, 0.75 * size);
    const x = (w - size - gap - more) / 2;
    const y = top + (tall - size) / 2;
    const beside = gates(x + size + gap, y, more, size, 3);
    const from = beside.says.y + beside.says.h;
    const r = min((y + size - from) / 3.3, more / 3.9, 110);
    return { x, y, size, ...beside, close: r < 34 ? null : { x: x + size + gap + more / 2, y: (from + y + size) / 2 + 0.12 * r, r } };
  }
  const size = min(wide, 0.7 * tall);
  return { x: (w - size) / 2, y: top, size, ...gates(edge, top + size + 8, wide, tall - size - 8, 6) };
}
const middle = ({ x, y, size }, s) => [x + ((s % 3) + 0.5) * (size / 3), y + (floor(s / 3) + 0.5) * (size / 3)];
/** `v` turned about `axis` by an angle. */
function turned(v, axis, angle) {
  const [c, s] = [cos(angle), sin(angle)];
  const d = v.reduce((sum, q, k) => sum + q * axis[k], 0) * (1 - c);
  return v.map((q, k) => {
    const [i, j] = [(k + 1) % 3, (k + 2) % 3];
    return q * c + (axis[i] * v[j] - axis[j] * v[i]) * s + axis[k] * d;
  });
}
/** A cross, or a nought for 1, `r` from its middle to its edge. */
function mark(c, side, x, y, r, style, width = 0.2 * r) {
  if (side) return disc(c, x, y, 0.92 * r, null, style, width);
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
/** The thread between two boxes, bent so that it passes a box between them. */
function thread(c, [x, y], [u, v], r, style, width, dash) {
  const [n, bend, points] = [24, 0.17, []];
  const off = r / hypot(u - x, v - y);
  let half = null;
  for (let k = 0; k <= n; k++) {
    const s = off + (1 - 2 * off) * (k / n);
    const side = 4 * bend * s * (1 - s);
    points.push([x + (u - x) * s - (v - y) * side, y + (v - y) * s + (u - x) * side]);
    if (k === n / 2) half = points.at(-1);
  }
  polyline(c, points, style, width, dash);
  return half;
}
/** Text in lines of at most `w` points, guessed from the size of its letters. */
function lined(text, w, size) {
  const most = max(8, floor(w / (0.5 * size)));
  const out = [""];
  for (const word of text.split(" ")) {
    if (out.at(-1) && out.at(-1).length + word.length >= most) out.push("");
    out[out.length - 1] += (out.at(-1) ? " " : "") + word;
  }
  return out;
}

const playing = ({ next, offer }) => next === "hand" && !offer;
/** What lies under a point: a gate, a box, or nothing. */
export function under({ x, y }, state) {
  const at = lay(state);
  const card = at.cards.find((it) => x >= it.x && x <= it.x + it.w && y >= it.y && y <= it.y + it.h);
  if (card) return { card: card.name };
  const [i, j] = [floor((3 * (x - at.x)) / at.size), floor((3 * (y - at.y)) / at.size)];
  return min(i, j) >= 0 && max(i, j) < 3 ? { box: 3 * j + i } : null;
}
const same = (p, q) => p && q && p.box === q.box && p.card === q.card;
/** The gate in hand. One starts with H, which every arrow along x takes to a sure mark. */
const held = ({ gate: name }) => name ?? "h";
/** The box that decides, for a CNOT that is half made. A turn's end or a new game forgets it. */
const first = ({ from }, frame) => (from && from.at === frame.at && !((frame.locked >> from.box) & 1) ? from.box : null);
/** The move that a press on box `s` would be, or null while it is the first of two boxes. */
function moveOf(keep, frame, s) {
  const name = held(keep);
  if (name !== "cnot") return { gate: name, a: s };
  const from = first(keep, frame);
  return from === null || from === s ? null : { gate: name, a: from, b: s };
}
/** What a press on `it` does. */
function press(it, { frame, keep }, view) {
  if (it?.card) {
    [keep.gate, keep.from] = [it.card, null];
    return;
  }
  if (frame.show || frame.over) {
    if (!frame.show && frame.since < 1) return; // the press that ended the game may have been one of two
    keep.from = null;
    view.act("begin");
  } else if (it?.box !== undefined && playing(frame)) {
    const move = moveOf(keep, frame, it.box);
    if (!move) {
      const again = first(keep, frame) === it.box;
      keep.from = again || (frame.locked >> it.box) & 1 ? null : { box: it.box, at: frame.at };
      return;
    }
    if (!allowed(frame, rulesOf(frame), move)) return;
    keep.from = null;
    view.act("play", move);
  } else return;
  view.play();
}
const hand = {
  cursor: "pointer",
  scroll: true,
  down(p, state) {
    const { keep } = state;
    keep.down = keep.over = under(p, state);
    return true;
  },
  move(p, state) {
    state.keep.over = under(p, state);
    return true;
  },
  over(p, state) {
    const it = under(p, state);
    if (same(it, state.keep.over) || (!it && !state.keep.over)) return false;
    state.keep.over = it;
    return true;
  },
  up(p, state, view) {
    const { keep, frame } = state;
    const [it, { down }] = [under(p, state), keep];
    keep.down = null;
    if (same(it, down) || (!it && !down)) press(it, state, view);
    // With a CNOT in hand a drag from one box to another plays it between them. With any other gate it lets go of it.
    else if (held(keep) === "cnot" && down?.box !== undefined && it?.box !== undefined && playing(frame)) {
      keep.from = (frame.locked >> down.box) & 1 ? null : { box: down.box, at: frame.at };
      if (keep.from) press(it, state, view);
    }
    if (p.touch) keep.over = null;
    return true;
  },
  cancel(p, { keep }) {
    keep.down = keep.over = null;
    return true;
  },
  leave(p, { keep }) {
    keep.over = null;
    return true;
  },
  keys: { " ": "Press the chosen box" },
  /** Arrow keys go to the nearest box or gate that way. Enter or the space bar presses, and Escape lets go of a CNOT's first box. */
  key(name, state, view) {
    const { keep } = state;
    const step = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, -1], ArrowDown: [0, 1] }[name];
    if (step) {
      const at = lay(state);
      const places = [...NAMES.keys()].map((i) => ({ it: { card: NAMES[i] }, at: [at.cards[i].x + at.cards[i].w / 2, at.cards[i].y + at.cards[i].h / 2] }));
      for (let s = 0; s < 9; s++) places.push({ it: { box: s }, at: middle(at, s) });
      const from = places.find(({ it }) => same(it, keep.over));
      if (!from) keep.over = { box: 4 };
      else {
        let best = Infinity;
        for (const { it, at: [x, y] } of places) {
          const [along, aside] = [(x - from.at[0]) * step[0] + (y - from.at[1]) * step[1], Math.abs((x - from.at[0]) * step[1]) + Math.abs((y - from.at[1]) * step[0])];
          if (along > 1 && along + 2.5 * aside < best) [best, keep.over] = [along + 2.5 * aside, it];
        }
      }
      return true;
    }
    if (name === "Escape") {
      keep.from = null;
      return true;
    }
    if (name !== "Enter" && name !== " ") return false;
    press(keep.over ?? null, state, view);
    return true;
  },
};

/** What a move would do to its box, in a few words, or why it cannot be made. */
export function foretell(frame, move) {
  const rules = rulesOf(frame);
  const box = move.b ?? move.a;
  if ((frame.locked >> box) & 1 || (frame.locked >> move.a) & 1) return "This box is locked.";
  if (move.gate === "measure" && frame.used[frame.turn] >= rules.meters) return "No measuring gate is left.";
  if (!open(frame, rules, box)) return "The other player has just played here.";
  const its = leads(frame, rules, move);
  if (its[0][1].locked !== frame.locked) {
    const why = move.gate === "measure" ? "It locks" : "It is full, so it locks";
    return its.length > 1 ? `${why}: cross or nought, an even chance.` : `${why} as a ${(its[0][1].down >> box) & 1 ? "nought" : "cross"}, for sure.`;
  }
  const v = arrows(its[0][1].t)[box];
  if (!v) return move.gate === "cnot" && !frame.arrows[box] ? "Still entangled." : "Entangled: no arrow of its own.";
  if (frame.arrows[box] && String(v) === String(frame.arrows[box])) return "Its arrow stays as it is.";
  return v[0] === 3 ? `The arrow points ${v[1] > 0 ? "up: a sure cross" : "down: a sure nought"}, for now.` : `The arrow lies level, along ${v[1] > 0 ? "+" : "−"}${"xyz"[v[0] - 1]}: cross or nought, an even chance.`;
}

function draw(c, state) {
  const { frame, theme, keep, params } = state;
  const { arrows: arms, locked, down, links: joined, stacks, move, since, count, closes, lines: won, last } = frame;
  const at = lay(state);
  const { size } = at;
  const cell = size / 3;
  const r = 0.25 * cell;
  const thin = max(1, size / 300);
  const rules = rulesOf(frame);
  const mine = playing(frame);
  const name = held(keep);
  const from = mine && name === "cnot" ? first(keep, frame) : null;
  const spot = mine ? keep.over?.box ?? null : null;
  const next = spot === null ? null : moveOf(keep, frame, spot);
  const can = next && allowed(frame, rules, next);
  const shut = (s) => (locked >> s) & 1;
  const ball = (s) => middle(at, s).map((v, k) => v - 0.03 * k * cell); // a little above the middle, for the words under it
  const box = (s, inset, style, dash = []) => {
    const [x, y] = middle(at, s);
    const d = cell / 2 - inset;
    polyline(c, [[x - d, y - d], [x + d, y - d], [x + d, y + d], [x - d, y + d], [x - d, y - d]], style, thin, dash);
  };
  for (const [s, light] of [[can || (spot !== null && !next && !shut(spot)) ? spot : null, 0.07], [from, 0.14]]) {
    if (s === null) continue;
    const [x, y] = middle(at, s);
    c.fillStyle = theme.veil(light);
    c.fillRect(x - cell / 2, y - cell / 2, cell, cell);
  }
  for (const k of [1, 2]) {
    polyline(c, [[at.x + k * cell, at.y], [at.x + k * cell, at.y + size]], theme.rule, 1.4 * thin);
    polyline(c, [[at.x, at.y + k * cell], [at.x + size, at.y + k * cell]], theme.rule, 1.4 * thin);
  }
  // The box just played on, dashed where nobody may play on it now.
  if (last >= 0 && !shut(last) && !frame.over) box(last, 0.02 * cell, theme.soft, frame.straight ? [] : [4, 5]);

  const fresh = ease(since / 0.45);
  for (const [a, b, alike] of joined) {
    const lit = spot === a || spot === b || from === a || from === b;
    const half = thread(c, ball(a), ball(b), 1.04 * r, theme.veil(lit ? 0.95 : 0.55), lit ? 2 * thin : 1.3 * thin, alike ? [] : [3, 4]);
    if (!alike || cell < 60) continue;
    disc(c, ...half, 8, theme.paper, theme.soft, 1);
    c.font = `13px ${SANS}`;
    c.textAlign = "center";
    c.textBaseline = "middle";
    c.fillStyle = theme.ink;
    c.fillText(alike > 0 ? "=" : "≠", half[0], half[1] + 0.5);
  }
  const after = can && params.preview !== "off" && next.gate !== "measure" ? arrows(gate(frame.t, next.gate, next.a, next.b)) : null;
  for (let s = 0; s < 9; s++) {
    const [x, y] = ball(s);
    const fall = shut(s) && move && (move.fell?.box === s || (move.gate === "all" && since < 2));
    if (shut(s)) {
      const grown = fall ? fresh : 1;
      const inLine = won.some((l) => l.includes(s));
      mark(c, (down >> s) & 1, x, y, 0.3 * cell * (0.6 + 0.4 * grown), theme.veil((won.length && !inLine ? 0.45 : 1) * (0.3 + 0.7 * grown)), 0.055 * cell);
    } else {
      const globe = new SpinBall([x, y], r);
      spin(c, state, globe, s, { after, about: s === spot && can ? next.gate : null, names: cell < 70 ? "off" : params.names, letters: min(15, max(9, 0.085 * cell)), thin });
    }
    if (cell < 70) continue;
    // Its number, and the gates stacked on it so far.
    c.font = `${min(12, 0.1 * cell).toFixed(1)}px ${SANS}`;
    c.textBaseline = "alphabetic";
    c.textAlign = "left";
    c.fillStyle = theme.soft;
    c.fillText(String(s + 1), x - 0.44 * cell, y - 0.32 * cell);
    const its = stacks[s];
    const most = floor(cell / 26);
    c.textAlign = "right";
    if (closes && !shut(s)) for (let k = 0; k < closes; k++) disc(c, x + (0.42 - 0.075 * (closes - 1 - k)) * cell, y - 0.355 * cell, 0.022 * cell + 1, k < count[s] ? theme.ink : null, theme.soft, 1);
    c.textAlign = "center";
    if (its.length) c.fillText((its.length > most ? "… " : "") + its.slice(-most).join(" "), x, y + 0.485 * cell);
  }
  won.forEach((line, k) => {
    const s = ease((since - 0.4 - 0.3 * k) / 0.45);
    if (!s) return;
    const [[x, y], [u, v]] = [middle(at, line[0]), middle(at, line[2])];
    const [x0, y0, x1, y1] = [x - 0.14 * (u - x), y - 0.14 * (v - y), u + 0.14 * (u - x), v + 0.14 * (v - y)];
    polyline(c, [[x0, y0], [x0 + (x1 - x0) * s, y0 + (y1 - y0) * s]], theme.veil(0.85), 3.5 * thin);
  });
  tray(c, state, at, { name, next, from, can, spot });
  if (at.close) closely(c, state, at.close, spot ?? (last >= 0 ? last : move?.a ?? 4), { after, about: spot !== null && can ? next.gate : null, thin });
}

/** One box again, large and with every direction named: the box under the pointer, or else the one played on last. */
function closely(c, state, { x, y, r }, s, { after, about, thin }) {
  const { frame, theme } = state;
  spin(c, state, new SpinBall([x, y], r), s, { after, about, names: "all", letters: min(19, 0.21 * r), thin: 1.2 * thin });
  c.font = `${min(13, 0.2 * r).toFixed(1)}px ${SANS}`;
  c.textAlign = "left";
  c.fillStyle = theme.soft;
  c.fillText(`Box ${s + 1}`, x - 1.75 * r, y - 1.42 * r);
}

/** One box's ball: the arrow, the marks at its two ends, the axis that the gate in hand turns it about, and dashed what that gate would do. */
function spin(c, { frame, theme }, globe, s, { after, about, names: told, letters, thin }) {
  const { arrows: arms, move, since } = frame;
  const { x, y, radius: r } = globe;
  const v = arms[s];
  const fresh = ease(since / 0.45);
  globe.glass(c, theme, { filled: !v, line: thin });
  if (r > 11) for (const side of [0, 1]) mark(c, side, ...globe.put([0, 0, side ? -1.4 : 1.4]), 0.18 * r, theme.veil(v?.[0] === 3 && v[1] === (side ? -1 : 1) ? 1 : 0.42), thin);
  const { axis } = GATES[about] ?? {};
  if (axis) {
    const far = told === "off" ? 1.16 : 1;
    polyline(c, [globe.beside(axis, -far), globe.beside(axis, far)], theme.soft, thin, [2, 3]);
    if (r > 22 && told === "off") {
      c.font = `italic 13px ${SERIF}`;
      c.textAlign = "center";
      c.textBaseline = "middle";
      c.fillStyle = theme.ink;
      c.fillText(about === "h" ? "x+z" : about[0], ...globe.beside(axis, 1.42));
      c.textBaseline = "alphabetic";
    }
  }
  const changed = after && String(after[s]) !== String(v);
  if (v) {
    const was = move?.was?.[s];
    const { axis: about, turn } = (move && GATES[move.gate]) ?? {};
    const moving = fresh < 1 && was && about && move.a === s;
    globe.spear(c, theme, moving ? turned(vector(was), about, turn * fresh) : vector(v), { strength: (changed ? 0.45 : 1) * (was || !move ? 1 : fresh) });
  }
  if (changed && after[s]) globe.spear(c, theme, vector(after[s]), { hollow: true });
  else if (changed) disc(c, x, y, 0.8 * r, null, theme.strong, 1.5 * thin);
  const will = changed ? after[s] : v;
  if (told !== "off") globe.names(c, theme, told === "all" ? SIX : will ? [will] : [], letters, will);
}

/** The gates, and under them what the one in hand would do. */
function tray(c, { frame, theme, keep }, { cards, says }, { name, next, from, spot }) {
  const shown = frame.show || frame.over ? null : name;
  const played = !playing(frame) || frame.show ? frame.move?.gate : null;
  for (const it of cards) {
    const { label } = GATES[it.name];
    const none = it.name === "measure" && frame.meters !== null && frame.used[frame.turn] >= frame.meters;
    const on = it.name === shown;
    const lit = on || (it.name === played && frame.since < 0.9);
    c.fillStyle = theme.veil(lit ? 0.16 : keep.over?.card === it.name ? 0.08 : 0.03);
    c.fillRect(it.x, it.y, it.w, it.h);
    c.strokeStyle = lit ? theme.strong : theme.rule;
    c.lineWidth = lit ? 1.8 : 1;
    c.strokeRect(it.x, it.y, it.w, it.h);
    const long = label.length > 3;
    const size = min(0.5 * it.h, long ? (1.55 * it.w) / label.length : 0.38 * it.w, long ? 15 : 21);
    c.font = `${size.toFixed(1)}px ${long ? SANS : SERIF}`;
    c.textAlign = "center";
    c.textBaseline = "middle";
    c.fillStyle = none ? theme.rule : lit ? theme.strong : theme.ink;
    c.fillText(label, it.x + it.w / 2, it.y + it.h / 2);
  }
  c.textBaseline = "alphabetic";
  const size = min(13, max(9, says.w / 24));
  if (says.h < 1.3 * size) return;
  const over = keep.over?.card;
  const about = over ?? (shown && playing(frame) ? name : null);
  let text = "";
  if (next) text = foretell(frame, next);
  else if (from !== null) text = `CNOT from box ${from + 1}. Now the box that it flips.`;
  else if (about === "cnot" && spot !== null) text = "First the box that decides, then the one that it flips.";
  else if (about) text = `${GATES[about].label}: ${GATES[about].does}.`;
  else if (frame.move && frame.move.gate !== "all" && !frame.over) text = told(frame.move);
  c.font = `${size.toFixed(1)}px ${SANS}`;
  c.textAlign = "left";
  c.fillStyle = theme.ink;
  lined(text, says.w, size).slice(0, floor(says.h / (1.3 * size))).forEach((line, i) => c.fillText(line, says.x, says.y + (1 + 1.3 * i) * size));
}

/** How the chances went, had every box been measured after each move: crosses above, noughts below. */
function course(c, { frame: { history }, theme, w, h }) {
  const [left, base, tall] = [22, h - 18, h - 26];
  const steps = history.length / 2;
  const n = max(steps - 1, 12);
  const at = (i, p) => [left + ((w - left - 8) * i) / n, base - tall * p];
  for (const p of [0, 0.5, 1]) polyline(c, [at(0, p), at(n, p)], p ? theme.line : theme.rule, 1, p === 0.5 ? [3, 4] : []);
  c.font = `11px ${SANS}`;
  c.textAlign = "right";
  c.fillStyle = theme.soft;
  [["0", 0], ["½", 0.5], ["1", 1]].forEach(([text, p]) => c.fillText(text, left - 5, at(0, p)[1] + 4));
  c.textAlign = "center";
  c.fillText("moves", at(n / 2, 0)[0], h - 4);
  [1, 0].forEach((side) => {
    const points = Array.from({ length: steps }, (_, i) => at(i, history[2 * i + side]));
    polyline(c, points, side ? theme.soft : theme.strong, side ? 1.5 : 2.2, side ? [6, 3] : []);
    mark(c, side, ...points.at(-1), 5, side ? theme.soft : theme.strong, 1.6);
  });
}

// --- words --------------------------------------------------------------------------------------------------------------------------------
const points = (v) => (v % 1 ? `${floor(v) || ""}½` : String(v));
const names = ({ show }, { rival, side }) => (show || rival === "friend" ? ["Crosses", "Noughts"] : side === "crosses" ? ["You", "The computer"] : ["The computer", "You"]);
/** The last move in words. */
function told({ gate: name, a, b, fell }) {
  const what = name === "measure" ? `Box ${a + 1} measured` : name === "cnot" ? `CNOT from box ${a + 1} to ${b + 1}` : `${GATES[name].label} on box ${a + 1}`;
  if (!fell) return `${what}.`;
  return `${what}${name === "measure" ? "" : ", which was its last gate"}: ${fell.sure ? "a sure" : "by chance a"} ${fell.down ? "nought" : "cross"}.`;
}
function story(frame, params) {
  const { over: ended, won, next, turn, offer, said, show, move, moves, result } = frame;
  const who = names(frame, params);
  const plural = (i) => who[i] !== "The computer";
  const intro = show ? "This is a show game: press the board to play. " : "";
  const again = show ? "" : " Press the board for the next game.";
  if (ended) {
    if (result === "tie") return `You agreed on a tie.${again}`;
    const how = result === "all" ? "Every box was measured at once. " : "";
    if (!won) return `${intro}${how}${frame.lines.length ? "Both have as many lines, so nobody wins." : "Nobody has a line."}${again}`;
    const i = won > 0 ? 0 : 1;
    return `${intro}${how}${who[i]} ${plural(i) ? "have" : "has"} three in a row.${again}`;
  }
  if (offer) {
    const [by, to] = [offer.by, 1 - offer.by];
    const what = offer.what === "tie" ? "a tie" : "to measure every box at once";
    return next === "computer" ? `You offer ${what}. The computer thinks it over.` : `${who[by]} ${plural(by) ? "offer" : "offers"} ${what}. ${params.rival === "friend" ? `${who[to]} can agree or play on.` : "You can agree or play on."}`;
  }
  const no = said ? `${who[said.by]} ${plural(said.by) ? "want" : "wants"} to play on. ` : "";
  const last = move && !said ? `${told(move)} ` : "";
  if (next === "hand" && !moves) return `${params.rival === "friend" ? `${who[turn]} start. ` : who[turn] === "You" ? "You start. " : ""}Pick a gate, then press a box. ${turn ? "Noughts are arrows that point down." : "Crosses are arrows that point up."}`;
  const now = next === "hand" ? (params.rival === "friend" ? `${who[turn]} are next.` : `It is your turn, with ${turn ? "noughts" : "crosses"}.`) : next === "computer" ? "The computer is about to move." : "";
  return `${intro}${no}${last}${now}`.trim();
}

export default define({
  name: "gate-noughts",
  title: "Noughts and crosses with gates",
  tab: "Noughts and gates",
  shape: "full",
  kind: "games",
  line: "Turn spins with quantum gates, entangle them, and measure three in a row.",
  thumb: { from: 12.6, to: 23.4, seconds: 9, width: 520 },
  params: {
    rules: choice("Level", [["free", "Free"], ["two", "Two gates"]], "free"),
    rival: choice("Play against", [["computer", "The computer"], ["friend", "Someone beside you"]], "computer"),
    level: choice("How the computer plays", [["any", "Anyhow"], ["slips", "With slips"], ["careful", "With care"], ["ordinary", "As if nothing were quantum"]], "slips", { when: ({ rival }) => rival === "computer" }),
    side: choice("You are", [["crosses", "Crosses"], ["noughts", "Noughts"]], "crosses", { when: ({ rival }) => rival === "computer" }),
    starts: choice("Who starts", [["turns", "In turns"], ["crosses", "Crosses"], ["noughts", "Noughts"]], "turns"),
    preview: choice("Show what a gate would do", [["on", "Yes"], ["off", "No"]], "on", { look: true, advanced: true, note: "A dashed arrow in the box under the pointer, and in every other that would change." }),
    names: choice("Names on the balls", [["off", "None"], ["own", "Where the arrow points"], ["all", "Every direction"]], "off", { look: true, note: "$|\\uparrow z\\rangle$ is up along $z$ and $|\\downarrow z\\rangle$ down, and so for $x$ and $y$." }),
    straight: choice("Play straight back on the same box", [["no", "Not allowed"], ["yes", "Allowed"]], "no", {
      advanced: true, when: ({ rules }) => rules === "free", note: "Allowed, two players can undo each other for as long as they like, until they agree on a tie.",
    }),
    closes: range("Gates that fill a box", [2, 4, 1], 2, { advanced: true, whole: true, when: ({ rules }) => rules === "two", note: "After so many it is measured and locked by itself. A CNOT counts for the box that it flips." }),
    meters: range("Measuring gates for each side", [0, 3, 1], 1, { advanced: true, whole: true, when: ({ rules }) => rules === "two" }),
    slips: range("Moves that the computer makes anyhow", [0, 100, 5], 100 * SLIPS.slips, { advanced: true, text: (v) => `${Math.round(v)}%`, when: ({ rival, level }) => rival === "computer" && level === "slips", note: "For the others it looks two moves ahead." }),
    pause: range("Seconds before a move that is not yours", [0.2, 3, 0.2], WAIT.move, { advanced: true, text: (v) => v.toFixed(1), when: ({ rival }) => rival === "computer" }),
  },
  clock: { unit: "s", step: 0.5, most: 0.1, pace: () => 1 },
  still: ({ rules }) => (rules === "two" ? 6.7 : 16.7),
  heavy: true, // the computer thinks for up to a fifth of a second
  backends: ["js"], // the state is made of whole numbers, which the library has no use for
  simulate: (params, { random }) => new GateNoughts(params, { random }),
  readings: ({ odds: [crosses, noughts], entangled, moves, locked, points: [x, o] }) => ({ crosses, noughts, entangled, moves, locked: [...Array(9).keys()].filter((a) => (locked >> a) & 1).length, crossesPoints: x, noughtsPoints: o }),
  again: { label: "New game", act: "begin", play: true },
  buttons: [
    { label: "Take back", act: "back", off: ({ back }) => !back },
    { label: "Offer a tie", act: "tie", play: true, when: ({ rules }) => rules === "free", off: (frame) => frame.show || !playing(frame) },
    { label: "Measure all", act: "whole", play: true, when: ({ rules }) => rules === "free", off: (frame) => frame.show || !playing(frame) },
    { label: "Agree", act: "agree", play: true, when: ({ rules }) => rules === "free", off: ({ offer, next }) => !offer || next !== "hand" },
    { label: "Play on", act: "refuse", play: true, when: ({ rules }) => rules === "free", off: ({ offer, next }) => !offer || next !== "hand" },
  ],
  pictures: {
    stage: canvas(draw, {
      hand,
      hint: "Press a gate, then a box.",
      label: "A board of three by three boxes. Each open box holds a ball with an arrow: up is a cross and down is a nought. A level one comes towards you or goes away along x, and points right or left along y, each with a colour of its own. An entangled box has no arrow, and a thread to those it is entangled with. Beside the board are twelve gates and, where there is room, one ball again with every direction named. Press a gate, then the box to play it on. For a CNOT press the box that decides and then the one that it flips, or drag from one to the other. With the keyboard, arrow keys choose, Enter presses and Escape lets go of the first box.",
    }),
    chart: canvas(course, { label: "The chances of crosses and of noughts to win if every box had been measured, after each move" }),
  },
  sound: {
    says: "Each box has a note of its own, rising from the top left to the bottom right. A gate sounds it, a CNOT sounds the two boxes that it joins one after the other, and a measurement is a knock, high for a cross and low for a nought. A line of three ends in a chord.",
    hear: ({ frame }, { frame: was }) => {
      if (frame.at === was.at || frame.round !== was.round || frame.moves <= was.moves || !frame.move) return [];
      const { move: { gate: name, a, b, fell }, lines: won } = frame;
      const side = (s) => 0.6 * ((s % 3) - 1);
      const note = (s, after = 0) => ({ pitch: scale(s), side: side(s), seconds: 0.5, loud: 0.18, after });
      const out = name === "all" ? [0, 1, 2].map((i) => ({ body: "knock", pitch: 220, loud: 0.25, after: 0.09 * i })) : name === "measure" ? [] : b === undefined ? [note(a)] : [note(a), note(b, 0.12)];
      if (fell) out.push({ body: "knock", pitch: fell.down ? 150 : 330, side: side(fell.box), loud: 0.3, after: out.length ? 0.22 : 0 });
      return won.length && !was.lines.length ? [...out, ...[262, 392, 523, 659].map((pitch) => ({ pitch, seconds: 1.4, loud: 0.12, after: 0.4 }))] : out;
    },
  },
  words: [
    "Every box holds a spin. Up is a cross and down is a nought, but all nine start level, where a measurement gives either with an even chance. Each turn is one quantum gate on an open box, or a measurement, which locks the box for good. Three locked in a row win.",
    STORY,
    "On the free level any number of gates can go on a box, but not straight on the one that the other player has just played on. You can offer a tie, or to measure every box at once. On the level of two gates the second gate on a box measures it, and each side has a single measuring gate. A dashed arrow shows what the gate in your hand would do.",
  ],
  tell: (frame, params) => {
    const { odds: [x, o], points: [crosses, noughts], show, entangled, moves, meters, used, closes } = frame;
    const who = names(frame, params);
    const left = (i) => (meters === null ? "" : `, ${max(meters - used[i], 0)} to measure with`);
    return {
      story: story(frame, params),
      figure: [percent(x), "for crosses if every box were measured now"],
      key: "The chances to win if every box had been measured after each move. Solid: crosses. Dashed: noughts.",
      rows: [
        ["For noughts", percent(o)],
        [`${who[0]}, points`, show ? "–" : points(crosses) + left(0)],
        [`${who[1]}, points`, show ? "–" : points(noughts) + left(1)],
        ["Moves", String(moves)],
        ["Entangled boxes", String(entangled)],
        ...(closes ? [["Gates that fill a box", String(closes)]] : []),
      ],
    };
  },
  notes: [
    ["What is quantum mechanics", "All of the state, exactly. These gates take arrows along an axis to arrows along an axis, or entangle them, so nine products of $X$, $Y$ and $Z$ describe all nine spins (a stabiliser state). A measurement finds up or down by Born's rule, and what is entangled with the box changes at once. For such states a single box is found up with the chance 0, $\\tfrac12$ or 1. Boards of several boxes come with smaller ones, such as $\\tfrac14$ for each way that two level boxes can turn out."],
    ["What is the game's", "That a box is locked once it is measured, that you cannot play straight back, and that a second gate measures by itself. In a laboratory the gates would also slip now and then."],
    ["Which way an arrow points", "You look at the balls from the front, a little from above. +x (pink) comes towards you and −x (green) goes away, so both look short. +y (gold) points to the right and −y (blue) to the left. The colour is the phase between up and down: none for +x, half a turn for −x, a quarter turn for ±y. On the wheel for the colour-blind +x is light, −x dark, +y orange and −y blue. Up and down have no phase, and so no colour. An arrow up is written $|\\uparrow z\\rangle$ and one down $|\\downarrow z\\rangle$, and along $x$ and $y$ in the same way. You can have those names on the balls."],
    ["An arrow that is gone", "An entangled box has no arrow of its own: whichever way you measure it alone, both answers are as likely. The threads show what it shares. With an = the two are sure to be found alike, with a ≠ opposite. A dashed thread means that they are linked in another way, which measuring up or down does not show."],
    ["Take it back", "Every gate has another that undoes it, for the state never forgets. $H$ undoes $H$, a quarter turn is undone by the one the other way, and a second CNOT between the same boxes undoes the first. Only a measurement is for good."],
    ["Quantum or not?", "Set the computer to play as if nothing were quantum: it turns a box to its own mark, locks it with the next move and plays the ordinary game. On the free level that does well. On the level of two gates it loses about four games in five to a player who looks two moves ahead, because a box with one gate on it can be turned over and closed by the other side. An entangled box cannot, for it has no arrow to turn."],
    ["How the computer plays", "With care it goes through every gate that it has and every answer to it, with each collapse weighed by its chance. It goes by the chances if all were measured then, and a little by what is locked. That is good play, not perfect play. It takes a tie if it is not ahead, and measures everything if it is not behind."],
    ["Others like it", "Allan Goff's game puts each mark in two squares, and has a lab here too. Qubit Tic Tac Toe, made at a Qiskit hackathon in Singapore in 2019, already had gates and measurements on nine qubits, which start at zero. The level start, the lock after two gates and the rule against playing straight back were chosen for this lab by letting computers play thousands of games."],
  ],
});
