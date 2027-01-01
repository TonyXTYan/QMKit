// Build the periodic table: a game in which electrons go into an atom one at a time, no two in the same state, and each one makes the next
// element. The sums are in atoms.js, and what has been measured is in elements.js.
//
// The levels stand under the part of the table that they fill: s, f, d and p from left to right, as in the long form of the table.

import { STORY, choice, define, range } from "./kit/define.js";
import { css, phaseColour } from "./kit/colour.js";
import { SANS, disc, pixels, polyline } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";
import { BOHR, POINTS, RULES, pictures, roomOf, size, step } from "./parts/atoms.js";
import { ELEMENTS, IONISATION, LETTERS, LISTED, SHELLS, irregular } from "./parts/elements.js";
import { light } from "./kit/light.js";

const { PI, abs, ceil, floor, log10, max, min, sin, sqrt } = Math;
const clamp = (v) => min(max(v, 0), 1);
const ease = (v) => clamp(v) ** 2 * (3 - 2 * clamp(v));

/** Seconds: a race, what a slip costs, how long the show rests when its table is full, and how long a finished race waits for the next player. */
export const TIME = { race: 60, slip: 2, rest: 5, idle: 25 };
const calm = ({ clock }) => clock !== "race";
/** What a record is for: games with other rules are not compared. */
const gameOf = ({ rule, clock, seconds = TIME.race, cost = TIME.slip }) => [rule, clock, ...(clock === "race" && (seconds !== TIME.race || cost !== TIME.slip) ? [seconds, cost] : [])].join(" ");
/** What the show does wrong on purpose: at this many electrons it tries this subshell, or lets go of an electron with this energy. */
const TRIES = { 2: "1s", 5: 0, 18: "3d" };
/** True if the last electron did not get in. */
const bounced = (last) => last?.what === "full" || last?.what === "low";
const pause = (z) => (z < 5 ? 0.62 : max(0.09, 0.42 * 0.93 ** (z - 5)));

// --- the table ----------------------------------------------------------------------------------------------------------------------------
/** The blocks of the long table, from left to right: `l`, and the first of their columns. */
const BLOCKS = [{ l: 0, first: 0 }, { l: 3, first: 2 }, { l: 2, first: 16 }, { l: 1, first: 26 }];
const FIRST = { 0: 0, 3: 2, 2: 16, 1: 26 };
/** The order in which the table is filled: for each element the subshell that it is counted to, and which electron of it that is, from 0. */
const orders = Object.fromEntries(Object.entries(RULES).map(([rule, { last, config }]) => {
  if (rule === "shared") return [rule, []];
  const full = Object.entries(rule === "real" ? regular(last) : config(last)).map(([key, count]) => [SHELLS[key], count]);
  return [rule, full.flatMap(([shell, count]) => Array.from({ length: count }, (_, k) => ({ shell, k })))];
}));
function regular(z) {
  const out = {};
  for (const { key, room } of Object.values(SHELLS)) if (z > 0) z -= out[key] = min(z, room);
  return out;
}
/** Where element `z` goes: `row` from 1, and `column` of the long table from 0. A new row starts with each s subshell. */
export function place(rule, z) {
  if (rule === "shared") return { row: 1, column: 0, l: 0 };
  const { shell, k } = orders[rule][z - 1];
  return spot(rule, z, shell, k);
}
/** The place that belongs to the electron `k`, from 0, of a subshell. */
function spot(rule, z, { n, l }, k) {
  const row = rule === "real" ? n + max(l - 1, 0) : n;
  // Helium goes with the others whose row is full, as in every table on a wall.
  return z === 2 ? { row: 1, column: 31, l: 1 } : { row, column: FIRST[l] + k, l };
}
/** True if a row of the table ends with element `z`. */
export const closes = (rule, z) => rule !== "shared" && z > 0 && (z === RULES[rule].last || place(rule, z + 1).row > place(rule, z).row);

// --- the game with its clock ------------------------------------------------------------------------------------------------------------------
/** Until somebody plays, it builds a table of its own, over and over. */
export class Periodic {
  t = 0;
  /** The furthest that anybody has come, by kind of electron and clock. */
  records = {};
  constructor(params) {
    Object.assign(this, { params, show: true });
    this.#clear();
  }
  #clear() {
    Object.assign(this, { z: 0, config: {}, spots: [], left: this.limit, started: false, over: false, slips: 0, last: null, newest: null, flash: null, since: 0, tried: false, mark: this.best });
  }
  get #name() {
    return gameOf(this.params);
  }
  /** Seconds in a race. */
  get limit() {
    return this.params.seconds ?? TIME.race;
  }
  get best() {
    return this.records[this.#name] ?? 0;
  }
  get rule() {
    return this.params.rule;
  }
  get next() {
    return step(this.rule, this.z + 1, this.config);
  }
  get racing() {
    return this.params.clock === "race" && !this.show;
  }
  /** An electron let go over a subshell. `at` is where in the picture, for the drawing alone. */
  #drop(key, at = null) {
    const { rule, next } = this;
    const level = next.levels.find((it) => it.key === key);
    if (!level) return;
    if (level.count >= roomOf(rule, SHELLS[key])) return this.#bounce({ what: "full", tried: key, key, at });
    // The lowest level with room is right by the sums, and the one that gains an electron by measurement. Where the two differ, both will do.
    const fine = next.right.includes(key);
    const what = fine ? "fits" : next.lowest.includes(key) ? "near" : "fell";
    this.#take(fine ? key : next.right[0], { what, tried: key, at }, level.energy);
  }
  /** An electron let go with an energy, in eV, that need not be a level's. It cannot stay there, so it falls, if there is room further down. */
  #release(energy, at = null) {
    const { levels, lowest, right } = this.next;
    const of = (key) => levels.find((it) => it.key === key).energy;
    if (energy >= of(right[0])) this.#take(right[0], { what: "fell", tried: null, at }, energy);
    else if (energy >= of(lowest[0])) this.#take(right[0], { what: "near", tried: lowest[0], at }, energy);
    else this.#bounce({ what: "low", tried: null, key: null, taken: levels.some((it) => it.energy <= energy), at });
  }
  #bounce(last) {
    Object.assign(this, { started: true, since: 0, last });
    this.#slip();
  }
  /** One electron more, in the subshell `to`. */
  #take(to, { what, tried, at }, energy) {
    const { rule, z, next, config: before } = this;
    // Without repulsion the levels of a shell can fill in any order, so there it is the player's.
    const after = rule === "alone" ? { ...before, [to]: (before[to] ?? 0) + 1 } : RULES[rule].config(z + 1);
    const from = Object.keys(before).find((k) => before[k] > (after[k] ?? 0)) ?? null;
    const lost = what === "fell" ? given(rule, z + 1, energy, next.levels.find((it) => it.key === to).energy) : 0;
    Object.assign(this, { started: true, since: 0 });
    this.last = this.newest = { what, tried, key: to, from, before, at, lost };
    this.z++;
    this.config = after;
    this.spots = [...this.spots, rule === "alone" ? spot(rule, this.z, SHELLS[to], after[to] - 1) : place(rule, this.z)];
    // It is still on its way out when the next electron comes.
    if (what === "fell") this.flash = { tried, key: to, seat: after[to] - 1, at, lost, from: this.t };
    if (!this.show && this.z > this.best) this.records = { ...this.records, [this.#name]: this.z };
    if (what === "fell") this.#slip();
    if (this.z === RULES[rule].last) this.#end();
  }
  #slip() {
    this.slips++;
    if (!this.racing) return;
    this.left -= this.params.cost ?? TIME.slip;
    if (this.left <= 0) this.#end();
  }
  #end() {
    this.left = max(this.left, 0);
    this.over = true;
    this.since = 0;
  }
  // --- what a hand can do ---
  /** Clears the table for somebody to play. */
  begin() {
    this.show = false;
    this.#clear();
  }
  drop(key, at) {
    if (this.show) this.begin();
    if (!this.over) this.#drop(key, at);
  }
  release(energy, at) {
    if (this.show) this.begin();
    if (!this.over) this.#release(energy, at);
  }
  /** Records from another day. Whichever is further stands. */
  recall(records) {
    for (const [name, z] of Object.entries(records)) this.records = { ...this.records, [name]: max(z, this.records[name] ?? 0) };
    if (!this.z || this.show) this.mark = this.best;
  }
  forget() {
    this.records = {};
    this.mark = 0;
  }
  advance(by) {
    this.t += by;
    if (this.racing && this.started && !this.over) {
      const run = min(by, this.left);
      [this.left, this.since, by] = [this.left - run, this.since + run, by - run];
      if (this.left > 1e-9) return;
      this.#end();
    }
    if (!this.show) {
      this.since += by;
      if (!this.over || !this.racing || this.since < TIME.idle) return;
      by = this.since - TIME.idle;
      this.show = true;
      this.#clear();
    }
    while (by > 1e-9) {
      const wait = this.over ? TIME.rest : this.last && this.last.what !== "fits" ? 1.5 : pause(this.z);
      const go = min(by, max(wait - this.since, 0));
      this.since += go;
      by -= go;
      if (this.since < wait - 1e-9) return;
      if (this.over) this.#clear();
      else if (this.rule === "real" && this.z in TRIES && !this.tried) {
        this.tried = true;
        const it = TRIES[this.z];
        if (typeof it === "string") this.#drop(it);
        else this.#release(it);
      } else {
        this.tried = false;
        this.#drop(this.next.right[0]);
      }
    }
  }
  set(params) {
    this.params = params;
    this.#clear();
    return true;
  }
  frame() {
    const { rule, z, config, spots, next, last, since, left, started, over, show, best, mark, records, slips, flash } = this;
    const was = z && last && !bounced(last) ? Object.fromEntries(step(rule, z, last.before).levels.map(({ key, energy }) => [key, energy])) : {};
    const levels = next.levels.map((it) => ({ ...it, was: was[it.key] ?? it.energy }));
    const { key = null, before } = this.newest ?? {};
    const { cloud, wave } = key ? pictures(rule, z, key, before) : { cloud: new Float64Array(POINTS), wave: new Float64Array(POINTS) };
    const seen = { cloud: cloud.slice(), wave: wave.slice() };
    return {
      z, config, spots, levels, last, since, left, started, over, show, best, mark, records, slips, flash: flash && { ...flash, age: this.t - flash.from }, key, seat: key ? config[key] - 1 : 0, right: next.right, ...seen,
      size: z ? size(rule, z, key) * BOHR : 0, spare: [seen.cloud, seen.wave],
    };
  }
}

// --- where things are ------------------------------------------------------------------------------------------------------------------------
const DEEP = 0.8; // the share of the height for energies up to 80 eV. All the rest is squeezed into what is left
/** How far down an energy in eV stands, from 0 to 1. */
export function depth(energy) {
  const [top, bend, bottom] = [0.6, 80, 2.2e5].map(log10);
  const e = log10(max(-energy, 0.6));
  return e < bend ? (DEEP * (e - top)) / (bend - top) : DEEP + ((1 - DEEP) * (e - bend)) / (bottom - bend);
}
/** The energy that stands that far down. All the way up an electron is free, and its energy is 0. */
export function energyAt(down) {
  const [top, bend, bottom] = [0.6, 80, 2.2e5].map(log10);
  if (down <= 0) return 0;
  return -(10 ** (down < DEEP ? top + (down / DEEP) * (bend - top) : bend + ((min(down, 1) - DEEP) / (1 - DEEP)) * (bottom - bend)));
}
/** The same without repulsion, for an energy over Z²: from the 1s level near the bottom to the 5th shell near the top. */
const lone = (energy) => (0.94 * log10(max(-energy, 0.45) / 0.45)) / log10(14 / 0.45);
const loneAt = (down) => (down <= 0 ? 0 : -0.45 * (14 / 0.45) ** (min(down, 1) / 0.94));
/** Everything's place in the picture. The long table has all 32 columns side by side. On a narrow screen the f block goes below the others. */
export function lay({ w, h, room = 0, head = 0, params }) {
  const edge = clamp(w / 900) * 16 + 8;
  const top = head + (head ? 16 : edge); // under the buttons comes the line that shows the time
  const tall = h - room - top - (room ? 10 : edge);
  const long = w > 1.15 * tall;
  const font = min(max(min(w / 62, tall / 34), 11), 22);
  const gap = long ? 0.35 : 0;
  const tile = long ? min((w - 2 * edge) / (32 + 3 * gap), (0.47 * tall) / 7) : min((w - 2 * edge) / 18, (0.36 * tall) / 9.4);
  const wide = long ? (32 + 3 * gap) * tile : 18 * tile;
  const x = (w - wide) / 2;
  const block = (l) => ({ 0: 0, 3: 1, 2: 2, 1: 3 })[l];
  const at = ({ row, column, l }) => {
    if (long) return [x + (column + gap * block(l)) * tile, top + (row - 1) * tile];
    if (l === 3) return [x + column * tile, top + (row + 1.4) * tile]; // under the rest: rows 6 and 7
    return [x + (column < 2 ? column : column - 14) * tile, top + (row - 1) * tile];
  };
  const under = top + (long ? 7 : 9.4) * tile;
  const strip = long ? 0 : min(0.13 * tall, 96);
  const say = { x: long ? x : edge + 2 * strip + 14, y: under + (long ? 0.35 * font : 8), w: 0, h: long ? 1.9 * font : strip };
  say.w = (long ? x + wide : w - edge) - say.x;
  // Without repulsion the third row has a d block already, and the fourth an f block.
  const alone = params?.rule === "alone";
  const free = alone ? 1.2 : 2.15; // half the height of the round pictures, in tiles
  const high = alone ? 1.9 : 2.8;
  const [discs, card] = long
    ? [
      [0, 1].map((k) => ({ x: x + (2 + gap + 3.5 + 6.8 * k) * tile, y: top + free * tile, r: free * tile })),
      { x: x + (16.4 + 2 * gap) * tile, y: top, w: 9.6 * tile, h: high * tile },
    ]
    : [
      [0, 1].map((k) => ({ x: edge + (k + 0.5) * strip + 4 * k, y: say.y + strip / 2, r: strip / 2 })),
      { x: x + 2.3 * tile, y: top, w: 9.5 * tile, h: high * tile },
    ];
  const y = say.y + say.h + (long ? 0.9 : 1.2) * font;
  const space = { y, h: top + tall - y };
  // In the long form a level is as wide as its part of the table, and an electron stands under the element that it makes.
  const seat = long ? tile : (w - 2 * edge - 42) / 16;
  let from = edge;
  const lanes = BLOCKS.map(({ l, first }) => {
    const across = long ? (2 * (2 * l + 1)) * tile : (2 * l + 1) * seat;
    const lane = { l, x: long ? x + (first + gap * block(l)) * tile : from, w: across };
    from += across + 14;
    return lane;
  });
  return { long, font, edge, tile, at, top, under, wide, x, say, discs, card, space, lanes, seat };
}
/** Half the height of a level. */
const thickness = (L) => min(L.long ? 0.42 * L.tile : 0.92 * L.seat, 0.075 * L.space.h, 19);
/** The levels in the picture: for each subshell its middle `y`, half its height `r`, and its lane. `glide` from 0 to 1 is how far it has moved to where it is now. */
export function shelves(L, { levels, z }, rule, glide = 1) {
  const thick = thickness(L);
  // Alone, electrons have the levels of hydrogen times Z², so they are shown over Z² to stay where they are.
  const down = rule === "alone" ? (energy, at) => lone(energy / max(at, 1) ** 2) : depth;
  const y = (energy, at) => L.space.y + thick + down(energy, at) * (L.space.h - 2 * thick);
  const out = levels.map((it) => {
    const [a, b] = [y(it.was, z), y(it.energy, z + 1)];
    return { ...it, ...SHELLS[it.key], lane: L.lanes.find(({ l }) => l === SHELLS[it.key].l), y: a + (b - a) * glide, r: thick };
  });
  for (const it of out) {
    const near = min(...out.filter((o) => o !== it && o.l === it.l).map((o) => abs(o.y - it.y)));
    it.r = min(thick, 0.42 * near);
  }
  for (const it of out) {
    const over = out.filter((o) => o.l === it.l && o.y < it.y).map((o) => o.y + o.r);
    it.clear = it.y - it.r - max(...over, -Infinity); // what is free above it, for its name
  }
  return out;
}
/** The middle of one electron's place on a level. Spins that point up come first, one for each shape, and then those that point down. */
function seatOf(L, { lane, y, r, l }, k) {
  const half = 2 * l + 1;
  if (L.long) return [lane.x + (k + 0.5) * L.tile, y];
  return [lane.x + ((k % half) + 0.5) * L.seat, y + (k < half ? -0.5 : 0.5) * r];
}
/** The level that a press at (x, y) is meant for: the nearest one of the lane there, or null. A finger may miss it by more than a mouse. */
export function under({ x, y, touch = true }, state) {
  const L = lay(state);
  if (y < L.space.y - 26 || x < 0 || x > state.w) return null;
  const ends = L.lanes.slice(1).map((lane, i) => (L.lanes[i].x + L.lanes[i].w + lane.x) / 2);
  ends[0] = max(ends[0], L.lanes[0].x + 46); // room for a finger on the narrow s levels
  const { l } = L.lanes[ends.filter((end) => x > end).length];
  const near = shelves(L, state.frame, state.params.rule).filter((it) => it.l === l).sort((a, b) => abs(a.y - y) - abs(b.y - y))[0];
  return near && abs(near.y - y) < near.r + (touch ? 30 : 12) ? near.key : null;
}

/** What an electron let go at a point would do: go for a level, `{ key }`, or start with the energy of that height, `{ energy }`. Null outside. */
export function aim(p, state) {
  const L = lay(state);
  const { y, h } = L.space;
  if (p.y < y - 26 || p.y > y + h + 8 || p.x < 0 || p.x > state.w) return null;
  // A level at the same height that has room will do as well, however far to the side.
  const { rule } = state.params;
  const level = shelves(L, state.frame, rule).filter((it) => it.count < roomOf(rule, it) && abs(it.y - p.y) <= it.r).sort((a, b) => abs(a.y - p.y) - abs(b.y - p.y))[0];
  const key = under(p, state) ?? level?.key;
  if (key) return { key };
  const thick = thickness(L);
  const down = (p.y - y - thick) / (h - 2 * thick);
  return { energy: rule === "alone" ? loneAt(down) * (state.frame.z + 1) ** 2 : energyAt(down) };
}

// --- the hand -------------------------------------------------------------------------------------------------------------------------------
/** Lets an electron go, or starts a game if none is on. */
function press(it, { frame }, view, at) {
  const { show, over, since } = frame;
  if (show || over) {
    if (over && !show && since < 1) return; // it was meant for the race that has just ended
    view.act("begin");
  } else if (it?.key) view.act("drop", it.key, at);
  else if (it) view.act("release", it.energy, at);
  else return;
  view.play();
}
/** Notes where the pointer is, and what it would do there. True if that is news. */
function follow(p, state) {
  const { keep } = state;
  const it = aim(p, state);
  const was = keep.spot;
  keep.at = it?.key ?? null;
  keep.spot = it && { x: p.x, y: p.y, touch: p.touch };
  return Boolean(was || it);
}
const hand = {
  cursor: "pointer",
  /** Takes an electron in hand over the levels. Before a game, and after one, any press starts one, unless the finger goes on to scroll. */
  down(p, state) {
    const { keep, frame: { show, over } } = state;
    if (show || over) return "loose";
    follow(p, state);
    return (keep.held = Boolean(keep.spot));
  },
  move(p, state) {
    return follow(p, state);
  },
  over(p, state) {
    return follow(p, state);
  },
  up(p, state, view) {
    const { keep, w, h } = state;
    press(keep.held ? aim(p, state) : null, state, view, [p.x / w, p.y / h]);
    keep.held = false;
    if (p.touch) keep.at = keep.spot = null;
    return true;
  },
  cancel(p, { keep }) {
    keep.held = false;
    keep.at = keep.spot = null;
    return true;
  },
  leave(p, { keep }) {
    keep.held = false;
    keep.at = keep.spot = null;
    return true;
  },
  keys: { " ": "Let the electron go", s: "To the lowest s level with room", p: "To the lowest p level", d: "To the lowest d level", f: "To the lowest f level" },
  /** S, P, D and F let an electron go over the lowest level of that kind with room. Arrow keys choose any level, and Enter or the space bar lets go. */
  key(name, state, view) {
    const { keep, frame: { levels }, params: { rule } } = state;
    keep.spot = null;
    const l = LETTERS.indexOf(name.toLowerCase());
    if (name.length === 1 && l >= 0) {
      const open = levels.filter(({ key, count }) => SHELLS[key].l === l && count < roomOf(rule, SHELLS[key]));
      press(open[0] ?? null, state, view);
      return true;
    }
    if (name === "Enter" || name === " ") {
      press(keep.at ? { key: keep.at } : null, state, view);
      return true;
    }
    const [side, down] = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, -1], ArrowDown: [0, 1] }[name] ?? [];
    if (side === undefined) return false;
    const all = shelves(lay(state), state.frame, rule);
    const here = all.find(({ key }) => key === keep.at) ?? all.find(({ key }) => key === "1s");
    if (keep.at === null || keep.at === undefined) keep.at = here.key;
    else if (side) {
      const order = BLOCKS.map((it) => it.l);
      const to = order[min(max(order.indexOf(here.l) + side, 0), 3)];
      keep.at = all.filter((it) => it.l === to).sort((a, b) => abs(a.y - here.y) - abs(b.y - here.y))[0].key;
    } else keep.at = all.filter((it) => it.l === here.l && (it.y - here.y) * down > 0).sort((a, b) => abs(a.y - here.y) - abs(b.y - here.y))[0]?.key ?? here.key;
    return true;
  },
};

// --- the picture --------------------------------------------------------------------------------------------------------------------------
const SMALL = "⁰¹²³⁴⁵⁶⁷⁸⁹";
const raised = (n) => [...String(n)].map((d) => SMALL[d]).join("");
const CORES = [[86, "Rn"], [54, "Xe"], [36, "Kr"], [18, "Ar"], [10, "Ne"], [2, "He"]];
/** A configuration in short, such as [Ar] 3d⁵ 4s¹. */
export function written(rule, z, config = RULES[rule].config(z)) {
  const [core, name] = (CORES.find(([n]) => n < z)) ?? [0, null];
  if (rule === "alone") {
    // Only the outermost shell, or the line would grow too long.
    const top = max(...Object.keys(config).map((key) => SHELLS[key].n));
    return [top > 1 && "…", ...Object.keys(config).filter((key) => SHELLS[key].n === top).sort((a, b) => SHELLS[a].l - SHELLS[b].l).map((key) => key + raised(config[key]))].filter(Boolean).join(" ");
  }
  const inner = core ? RULES.real.config(core) : {};
  const rest = Object.keys(config).filter((key) => !inner[key]).sort((a, b) => SHELLS[a].n - SHELLS[b].n || SHELLS[a].l - SHELLS[b].l);
  return [name && `[${name}]`, ...rest.map((key) => key + raised(config[key]))].filter(Boolean).join(" ");
}

/** The real shapes of l = 0 to 3 on the unit sphere, each at most 1 in size. */
const SHAPES = [
  [() => 1],
  [(x) => x, (x, y) => y, (x, y, z) => z],
  [(x, y) => 2 * x * y, (x, y, z) => 2 * y * z, (x, y, z) => (3 * z * z - 1) / 2, (x, y, z) => 2 * x * z, (x, y) => x * x - y * y],
  [
    (x, y) => y * (3 * x * x - y * y), (x, y, z) => 5.196 * x * y * z, (x, y, z) => 0.727 * y * (5 * z * z - 1), (x, y, z) => (z * (5 * z * z - 3)) / 2,
    (x, y, z) => 0.727 * x * (5 * z * z - 1), (x, y, z) => 2.598 * z * (x * x - y * y), (x, y) => x * (x * x - 3 * y * y),
  ],
];
/** The state of the newest electron, seen from a little above: for each pixel the strongest place along the line of sight, coloured by its sign. */
function orbital(c, { x, y, r }, { frame: { wave, key, seat }, theme, keep, ratio = 1, still, w }) {
  const { l } = SHELLS[key];
  const shape = SHAPES[l][seat % (2 * l + 1)];
  const n = min(ceil(2 * r * (still ? 1 : ratio)), 150);
  const [ca, sa, cb, sb] = [Math.cos(0.5), sin(0.5), Math.cos(0.4), sin(0.4)];
  const hues = [phaseColour(1, 0), phaseColour(-1, 0)];
  const { ground } = theme;
  const encode = (v) => 255 * (v <= 0.0031308 ? 12.92 * v : 1.055 * v ** (1 / 2.4) - 0.055);
  pixels(c, {
    width: n, height: n, at: [x - r, y - r, 2 * r, 2 * r], keep: (keep.orbital ??= {}), key: `${key} ${seat} ${wave[8]} ${wave[20]} ${theme.name} ${n} ${w}`,
    fill(out) {
      for (let j = 0; j < n; j++) {
        for (let i = 0; i < n; i++) {
          const [u, v] = [(2 * (i + 0.5)) / n - 1, 1 - (2 * (j + 0.5)) / n];
          let most = 0;
          const reach = 1 - u * u - v * v;
          for (let k = 0; reach > 0 && k < 30; k++) {
            const d = sqrt(reach) * ((2 * (k + 0.5)) / 30 - 1);
            const s = max(sqrt(u * u + v * v + d * d), 1e-6);
            const [a, b, e] = [u / s, (v * cb + d * sb) / s, (d * cb - v * sb) / s]; // b is up
            const at = s * (POINTS - 1);
            const p = floor(at);
            const value = (wave[p] + (wave[min(p + 1, POINTS - 1)] - wave[p]) * (at - p)) * shape(a * ca + e * sa, e * ca - a * sa, b);
            if (abs(value) > abs(most)) most = value;
          }
          const light = clamp(abs(most)) ** 0.9;
          const hue = hues[most < 0 ? 1 : 0];
          for (let q = 0; q < 3; q++) out[4 * (j * n + i) + q] = encode(clamp(ground[q] + (hue[q] * (theme.light ? 0.62 : 1) - ground[q]) * light));
          out[4 * (j * n + i) + 3] = 255;
        }
      }
    },
  });
}
/** The whole atom: brighter where there are more electrons at that distance from the middle. */
function atom(c, { x, y, r }, { frame: { cloud }, theme }) {
  const g = c.createRadialGradient(x, y, 0, x, y, r);
  const most = max(...cloud, 1);
  for (let i = 0; i < POINTS; i += 1) g.addColorStop(i / (POINTS - 1), theme.veil((0.95 * (cloud[i] / most) ** 0.6 * clamp((POINTS - 1 - i) / 8)).toFixed(3)));
  c.fillStyle = g;
  c.beginPath();
  c.arc(x, y, r, 0, 2 * PI);
  c.fill();
  disc(c, x, y, max(1.2, 0.02 * r), theme.strong);
}

/** An electron, with its spin as an arrow where there is room for one. */
function electron(c, [x, y], r, up, theme, light = 1) {
  disc(c, x, y, r, light < 1 ? theme.veil(light) : theme.strong);
  if (r < 4.5) return;
  const [a, b] = [0.55 * r, up ? -1 : 1];
  const width = max(1.1, 0.17 * r);
  polyline(c, [[x, y - a * b], [x, y + a * b]], theme.paper, width);
  polyline(c, [[x - 0.6 * a, y + 0.35 * a * b], [x, y + a * b], [x + 0.6 * a, y + 0.35 * a * b]], theme.paper, width);
}

function draw(c, state) {
  const { frame, params: { rule }, theme } = state;
  const { z, last, since, show, over } = frame;
  const L = lay(state);
  tiles(c, L, state);
  if (z) {
    atom(c, L.discs[0], state);
    orbital(c, L.discs[1], state);
    if (L.long && L.tile > 21) {
      c.font = `${(0.72 * L.font).toFixed(1)}px ${SANS}`;
      c.fillStyle = theme.soft;
      c.textAlign = "center";
      for (const [i, words] of ["The whole atom", "The newest electron"].entries()) c.fillText(words, L.discs[i].x, L.discs[i].y + L.discs[i].r + 0.95 * L.font);
      c.textAlign = "left";
    }
  }
  card(c, L, state);
  clock(c, L, state);

  const all = shelves(L, frame, rule, bounced(last) ? 1 : ease(since / 0.22));
  scale(c, L, all, rule, theme);
  // The levels may have moved under a pointer that has not.
  const { at = null, spot, held } = state.keep;
  const aimed = show || over ? null : spot ? aim(spot, state) : at && { key: at };
  const help = !over && !show && since > (z < 4 ? 1 : 3) ? frame.right[0] : null;
  for (const it of all) shelf(c, L, it, state, { aim: it.key === aimed?.key, help: it.key === help });
  if (spot && aimed) holding(c, L, state, aimed, held);
  if (last) flight(c, L, all, state);
  if (frame.flash) shine(c, L, all, state);
  speak(c, L, state);
}

function tiles(c, L, { frame: { z, spots, since, last, best }, params: { rule }, theme }) {
  const { tile } = L;
  const inset = max(0.5, 0.03 * tile);
  const now = spots[z - 1];
  const fresh = bounced(last) ? 1 : ease(since / 0.25);
  const flash = closes(rule, z) ? 1 - clamp(since / 0.9) : 0;
  for (let k = rule === "shared" ? z : 1; k <= z; k++) {
    if (!k) break;
    const at = spots[k - 1];
    const [x, y] = L.at(at);
    const newest = k === z;
    const kin = !newest && at.column === now.column && at.l === now.l;
    const grow = newest ? 0.82 + 0.18 * fresh : 1;
    const d = (tile - 2 * inset) * grow;
    const [a, b] = [x + (tile - d) / 2, y + (tile - d) / 2];
    c.fillStyle = newest ? theme.strong : kin ? theme.veil(0.3) : flash && at.row === now.row ? theme.veil(0.12 + 0.6 * flash) : theme.veil(0.12);
    c.fillRect(a, b, d, d);
    if (kin) {
      c.strokeStyle = theme.strong;
      c.lineWidth = max(1, 0.05 * tile);
      c.strokeRect(a, b, d, d);
    }
    const ink = newest ? theme.paper : theme.ink;
    if (tile >= 14) {
      c.fillStyle = ink;
      c.textAlign = "center";
      c.font = `${newest ? 600 : 400} ${(tile * (tile > 29 ? 0.44 : 0.52)).toFixed(1)}px ${SANS}`;
      c.fillText(ELEMENTS[k - 1][0], x + tile / 2, y + tile * (tile > 29 ? 0.75 : 0.68));
      if (tile > 29) {
        c.font = `${(0.25 * tile).toFixed(1)}px ${SANS}`;
        c.textAlign = "left";
        c.fillText(String(k), x + 0.1 * tile, y + 0.31 * tile);
      }
    }
    // A dot for a ground state that does not follow the regular order.
    if (rule === "real" && irregular(k) && tile > 11) disc(c, x + tile * 0.84, y + tile * 0.18, max(1.3, 0.055 * tile), ink);
  }
  // Outlines for what has been reached before, up to the record.
  const taken = new Set(rule === "alone" ? spots.map(({ row, column }) => 32 * row + column) : []);
  for (let k = z + 1; k <= best && rule !== "shared"; k++) {
    const at = place(rule, k);
    if (taken.has(32 * at.row + at.column)) continue;
    const [x, y] = L.at(at);
    c.strokeStyle = k === best ? theme.strong : theme.rule;
    c.lineWidth = k === best ? max(1.5, 0.06 * tile) : 1;
    c.strokeRect(x + 1.5, y + 1.5, tile - 3, tile - 3);
    if (tile < 14 || rule === "alone") continue; // there a row fills in any order, so a square has no element of its own yet
    c.fillStyle = k === best ? theme.strong : theme.soft;
    c.textAlign = "center";
    c.font = `400 ${(tile * (tile > 29 ? 0.44 : 0.52)).toFixed(1)}px ${SANS}`;
    c.fillText(ELEMENTS[k - 1][0], x + tile / 2, y + tile * (tile > 29 ? 0.75 : 0.68));
  }
  c.textAlign = "left";
  if (rule === "shared" && z > 1) {
    const [x, y] = L.at(now);
    c.fillStyle = theme.ink;
    c.font = `${L.font.toFixed(1)}px ${SANS}`;
    c.fillText(`${z} elements`, x, y + tile + 1.2 * L.font);
    c.fillText("on one square", x, y + tile + 2.4 * L.font);
  }
}

/** Beside the table: the element that has just been made. */
function card(c, L, { frame: { z, config }, params: { rule }, theme }) {
  if (!z) return;
  const { x, y, h } = L.card;
  const [symbol, name] = ELEMENTS[z - 1];
  const big = L.long ? h : 0.94 * h;
  c.strokeStyle = theme.soft;
  c.lineWidth = 1;
  c.strokeRect(x + 0.5, y + 0.5, big - 1, big - 1);
  c.fillStyle = theme.strong;
  c.textAlign = "center";
  c.font = `600 ${(0.5 * big).toFixed(1)}px ${SANS}`;
  c.fillText(symbol, x + big / 2, y + 0.78 * big);
  c.font = `${(0.2 * big).toFixed(1)}px ${SANS}`;
  c.textAlign = "left";
  c.fillText(String(z), x + 0.09 * big, y + 0.27 * big);
  const line = min(max(0.21 * h, 10.5), 1.25 * L.font);
  const left = x + big + 0.6 * line;
  c.font = `${line.toFixed(1)}px ${SANS}`;
  c.fillText(name, left, y + 1.05 * line);
  c.font = `${(0.86 * line).toFixed(1)}px ${SANS}`;
  c.fillStyle = theme.ink;
  c.fillText(rule === "shared" ? `1s, ${z} times` : written(rule, z, config), left, y + 2.35 * line);
}
/** Where the line that shows the time is: over the table, and clear of the buttons over that. */
export const lineAt = ({ top }) => top - 7;
/** The seconds that are left, in figures and as a line along the top, and the record. */
function clock(c, L, { frame: { z, left, show, over, started, best, mark }, params, theme, w }) {
  const { card: { x, y, h, w: wide }, font } = L;
  const line = min(max(0.21 * h, 10.5), 1.25 * font);
  const big = L.long ? h : 0.94 * h;
  if (show ? best : mark) {
    const now = !show && z > mark;
    c.fillStyle = now ? theme.strong : theme.soft;
    c.font = `${now ? 600 : 400} ${(0.86 * line).toFixed(1)}px ${SANS}`;
    c.textAlign = "right";
    c.fillText(now ? "New record" : `Record ${ELEMENTS[best - 1][0]} ${best}`, x + wide - 0.3 * line, y + h - 0.12 * line);
    c.textAlign = "left";
  }
  if (show || params.clock !== "race") return;
  c.fillStyle = theme.strong;
  c.font = `600 ${(1.15 * line).toFixed(1)}px ${SANS}`;
  // Beside the name where there is no third line.
  const beside = h < 3.9 * line;
  c.textAlign = beside ? "right" : "left";
  c.fillText(`${ceil(left)} s`, beside ? x + wide - 0.3 * line : x + big + 0.6 * line, beside ? y + 1.05 * line : y + h - 0.12 * line);
  c.textAlign = "left";
  if (!started || over) return;
  c.fillRect(0, lineAt(L), w * (left / params.seconds), 3);
}

/** Faint lines that say how high the levels are. */
function scale(c, L, all, rule, theme) {
  if (rule === "alone" || L.space.h < 150) return;
  const thick = thickness(L);
  c.font = `${max(10, 0.68 * L.font).toFixed(1)}px ${SANS}`;
  c.textAlign = "left";
  const right = L.lanes[3].x + L.lanes[3].w;
  for (const e of [1, 10, 100]) {
    const y = L.space.y + thick + depth(-e) * (L.space.h - 2 * thick);
    polyline(c, [[L.lanes[0].x, y], [right, y]], theme.line, 1, [2, 5]);
    c.fillStyle = theme.soft;
    // The words stand in the f lane, which is empty the longest, and give way to a level there.
    if (all.every((it) => it.l !== 3 || abs(it.y - y) > it.r + 2 * L.font)) c.fillText(`−${e} eV`, L.lanes[1].x, y - 3);
  }
}

function shelf(c, L, it, { frame, params: { rule }, theme }, { aim, help }) {
  const { key, count, lane, y, r, l } = it;
  const { last, since } = frame;
  const half = 2 * l + 1;
  const full = count >= roomOf(rule, it);
  const high = L.long ? r : r + 1;
  const radius = L.long ? min(0.8 * r, 0.36 * L.tile) : min(0.44 * r, 0.4 * L.seat);
  const struck = last?.what === "full" && last.key === key ? 1 - clamp(since / 0.9) : 0;
  if (aim || struck) {
    c.fillStyle = theme.veil(struck ? 0.35 * struck : 0.14);
    c.fillRect(lane.x - 3, y - high - 2, lane.w + 6, 2 * high + 4);
  }
  if (r < 2.6) {
    polyline(c, [[lane.x, y], [lane.x + lane.w, y]], theme.bar, max(1, r));
    return;
  }
  c.fillStyle = aim || struck ? theme.well : theme.paper;
  c.fillRect(lane.x, y - high, lane.w, 2 * high);
  if (struck) {
    c.fillStyle = theme.veil(0.4 * struck);
    c.fillRect(lane.x, y - high, lane.w, 2 * high);
  }
  c.strokeStyle = full && !struck ? theme.rule : theme.soft;
  c.lineWidth = 1;
  c.strokeRect(lane.x, y - high, lane.w, 2 * high);
  if (help) {
    const [a, b, d, e] = [lane.x - 5, y - high - 7 - 0.9 * L.font, lane.x + lane.w + 5, y + high + 5];
    polyline(c, [[a, b], [d, b], [d, e], [a, e], [a, b]], theme.strong, 1.6, [6, 5]);
  }
  if (rule === "shared" && key === "1s") {
    const seen = min(count, max(floor(lane.w / (2.4 * radius)), 1));
    for (let k = 0; k < seen; k++) electron(c, [lane.x + ((k + 0.5) * lane.w) / max(seen, 1), y], radius, k % 2 === 0, theme);
  } else {
    // The newest is still on its way.
    const flying = last && !bounced(last) && last.key === key && since < arrival(last) ? frame.seat : -1;
    for (let k = 0; k < it.room; k++) {
      const at = seatOf(L, it, k);
      if (k < count && k !== flying) electron(c, at, radius, k < half, theme, full ? 0.66 : 1);
      else if (radius > 2) disc(c, ...at, radius * 0.8, null, theme.rule, 1);
    }
  }
  if (r > 6 && it.clear > 1.1 * L.font + 2) {
    c.font = `${max(11, 0.86 * L.font).toFixed(1)}px ${SANS}`;
    c.fillStyle = full ? theme.soft : theme.strong;
    c.textAlign = "left";
    c.fillText(rule === "shared" && key === "1s" ? `1s: ${count}` : key, lane.x, y - high - 4);
  }
}
const arrival = ({ what }) => (what === "fits" ? 0.16 : 0.62);

const mix = (a, b, s) => a.map((v, i) => v + (b[i] - v) * s);
/** The size of an electron that is on its way. */
const loose = (L) => (L.long ? min(0.34 * L.tile, 13) : 0.36 * L.seat);
/** The electron in hand, and how high it is held where there is no level. */
function holding(c, L, { keep: { spot: { x, y, touch } }, theme }, { key, energy }, held) {
  if (!key) {
    polyline(c, [[L.lanes[0].x, y], [L.lanes[3].x + L.lanes[3].w, y]], theme.soft, 1, [3, 4]);
    const right = x < L.x + L.wide / 2;
    tag(c, energy ? `−${volts(-energy)}` : "0 eV, free", [x + (right ? 1 : -1) * (held && touch ? 46 : loose(L) + 9), y - 7], max(11.5, 0.86 * L.font), right, theme);
  }
  if (held) electron(c, [x, y], loose(L) * 1.15, true, theme);
  else if (!key) disc(c, x, y, loose(L), null, theme.strong, 1.5);
  if (held && touch) disc(c, x, y, 38, null, theme.strong, 2); // around the finger that hides it
}
/** Words on a patch of the background, to the right of a point or to the left. */
function tag(c, text, [x, y], px, right, theme, light = 1) {
  c.font = `600 ${px.toFixed(1)}px ${SANS}`;
  const wide = c.measureText(text).width;
  c.fillStyle = theme.sheer((theme.light ? 0.8 : 0.75) * light);
  c.fillRect(right ? x - 4 : x - wide - 4, y - px, wide + 8, 1.35 * px);
  c.fillStyle = theme.veil(light.toFixed(3));
  c.textAlign = right ? "left" : "right";
  c.fillText(text, x, y);
  c.textAlign = "left";
}

/** Where a fall starts, and where it ends. */
function fall(L, all, { tried, key, at }, seat, { w, h, params: { rule } }) {
  const [first, to] = [tried, key].map((k) => all.find((it) => it.key === k));
  if (!to) return null;
  const start = at ? [at[0] * w, at[1] * h] : first ? [first.lane.x + min(first.lane.w / 2, L.tile), first.y] : [L.x + L.wide / 2, L.space.y];
  return { first, start, end: seatOf(L, to, rule === "shared" ? 0 : seat), up: seat < 2 * to.l + 1 };
}
/** The electron on its way to its place, back from a full level, or down from where it was too high. */
function flight(c, L, all, state) {
  const { frame: { last, since, seat }, theme, w, h } = state;
  const { what, tried, at } = last;
  const r = loose(L);
  if (what === "low") {
    // Out again, the way it came.
    if (since > 0.75 || !at) return;
    const [x, y] = [at[0] * w, at[1] * h];
    return electron(c, [x, y + (L.space.y - 4 - y) * ease(since / 0.7)], r, true, theme, 1 - clamp((since - 0.5) / 0.25) * 0.9);
  }
  const top = ({ lane }) => [lane.x + lane.w / 2, L.space.y - 4];
  if (what === "full") {
    const first = all.find((it) => it.key === tried);
    if (since > 0.75 || !first) return;
    const s = since / 0.75;
    const [x, y] = at ? [at[0] * w, at[1] * h] : top(first);
    const lip = first.y - max(first.r, 3) - r;
    const high = L.space.y - 4;
    return electron(c, [x + (s > 0.35 ? 34 * (s - 0.35) : 0), s < 0.35 ? y + (lip - y) * (s / 0.35) ** 2 : lip - (lip - high) * 0.6 * sin(PI * ((s - 0.35) / 0.65))], r, true, theme, 1 - clamp((s - 0.7) / 0.3) * 0.9);
  }
  if (since >= arrival(last)) return;
  const way = fall(L, all, last, seat, state);
  if (!way) return;
  const { first, start, end, up } = way;
  if (what === "fits") electron(c, mix(at ? start : [end[0], L.space.y - 4], end, ease(since / arrival(last))), r, up, theme);
  else if (since < 0.14 && !at && first) electron(c, mix(top(first), start, since / 0.14), r, up, theme);
  else electron(c, mix(start, end, ease((since - 0.3) / 0.32)), r, up, theme);
}

// --- the light ------------------------------------------------------------------------------------------------------------------------------
const NM = 1239.842; // electronvolts times nanometres
/**
 * The light, in eV, of a fall in atom `z` from the energy `from` to the level at `to`. The sums hold the next electron too tightly, helium's by
 * half, so of a real atom they give the share of the way down, and the whole way is the measured energy that takes the electron off again.
 */
export function given(rule, z, from, to) {
  const whole = rule === "real" && z <= LISTED ? IONISATION[z - 1] : -to;
  return (1 - from / to) * whole;
}
const HUES = [[1.65, "infrared"], [2, "red"], [2.1, "orange"], [2.18, "yellow"], [2.5, "green"], [2.75, "blue"], [3.26, "violet"], [124, "ultraviolet"], [Infinity, "X-rays"]];
/** What light of this energy, in eV, is called. */
export const lightName = (energy) => HUES.find(([to]) => energy < to)[1];
/** How strong it is drawn: 0 for none, 1 for 25 eV, which is about the most that a fall to the outermost level gives in a real atom. */
export const strength = (energy) => min(log10(1 + energy / 0.5) / log10(51), 1.5);
/** An energy in words, to three digits. */
const volts = (energy) => (energy < 1e4 ? `${energy < 0.995 ? energy.toFixed(2) : +energy.toPrecision(3)} eV` : `${+(energy / 1e3).toPrecision(3)} keV`);
/**
 * The light of a fall, as a wave that spreads from half way down. The more energy, the brighter it is, the further it reaches and the
 * closer its crests are. It has its colour where the eye would see one, and no colour otherwise.
 */
function shine(c, L, all, state) {
  const { frame: { flash }, theme, w, h } = state;
  const age = flash.age - 0.4;
  const much = strength(flash.lost);
  const life = 0.8 + 1.1 * min(much, 1);
  if (age < 0 || age > life) return;
  const way = fall(L, all, flash, flash.seat, state);
  if (!way) return;
  const [x, y] = mix(way.start, way.end, 0.5);
  const s = age / life;
  const seen = lightName(flash.lost) !== "infrared" && flash.lost < 3.26;
  const [red, green, blue] = seen ? css(light(NM / flash.lost).map((v) => (theme.light ? 0.6 * v : 0.1 + 1.6 * v))).match(/[\d.]+/g) : theme.veil(1).match(/\d+/g);
  const veil = (a) => `rgb(${red} ${green} ${blue} / ${a.toFixed(3)})`;
  const bright = 0.35 + 0.65 * min(much, 1);
  if (age < 0.45) {
    const wide = 16 + 0.24 * min(w, h) * much;
    const g = c.createRadialGradient(x, y, 0, x, y, wide);
    for (const [at, a] of [[0, 0.95], [0.3, 0.4], [1, 0]]) g.addColorStop(at, veil(a * bright * (1 - age / 0.45)));
    disc(c, x, y, wide, g);
  }
  const front = (0.06 + 0.8 * much) * max(w, h) * (1 - (1 - s) ** 2);
  const [crests, apart] = [2 + Math.round(7 * min(much, 1.3)), 42 / (1 + 2.4 * much)];
  for (let i = 0; i < crests; i++) {
    const r = front - i * apart;
    if (r > 3) disc(c, x, y, r, null, veil(bright * sin((PI * (i + 0.5)) / crests) * (1 - s) ** 1.2), 1.2 + 2.6 * min(much, 1));
  }
  const right = x < L.x + L.wide / 2;
  tag(c, volts(flash.lost), [x + (right ? 14 : -14), y + 5], L.font * (0.95 + 0.7 * much), right, theme, 1 - clamp((s - 0.6) / 0.4));
}

/** What has just happened, in a line between the table and the levels, or beside the atom on a narrow screen. */
function speak(c, L, { frame, params, theme, still }) {
  const { say, long, font, space } = L;
  const text = message(frame, params);
  const call = frame.show && !still ? "Press anywhere to play" : "";
  const px = long ? min(1.25 * font, (1.86 * say.w) / max(text.length + call.length, 40)) : min(1.15 * font, 17);
  if (call) {
    c.font = `600 ${px.toFixed(1)}px ${SANS}`;
    c.fillStyle = theme.strong;
    c.textAlign = long ? "right" : "left";
    c.fillText(call, long ? say.x + say.w : say.x, long ? say.y + 1.35 * px : say.y - 0.4 * px);
  }
  c.font = `${px.toFixed(1)}px ${SANS}`;
  c.fillStyle = theme.strong;
  c.textAlign = "left";
  if (long) c.fillText(text, say.x, say.y + 1.35 * px);
  else {
    const lines = wrap(c, text, say.w).slice(0, 5);
    const from = say.y + say.h / 2 - ((lines.length - 1) / 2) * 1.25 * px + 0.35 * px;
    lines.forEach((it, i) => c.fillText(it, say.x, from + i * 1.25 * px));
  }
  if (!frame.over || frame.show) return;
  // The end of a game goes over the levels, large.
  const { z, left } = frame;
  const all = z === RULES[params.rule].last;
  const lines = [all ? "The whole table" : `You reached ${name(z)}`, all && params.clock === "race" ? `with ${left.toFixed(1)} s left` : `element ${z} of ${RULES[params.rule].last}, ${standing(frame)}`, "Press to play again"];
  c.fillStyle = theme.sheer(theme.light ? 0.92 : 0.9);
  const middle = L.x + L.wide / 2;
  const line = min(0.16 * space.h, 2.6 * font);
  const across = min(L.wide, 15 * line);
  c.fillRect(middle - across / 2, space.y + 0.12 * space.h, across, 4.6 * line);
  c.textAlign = "center";
  lines.forEach((it, i) => {
    c.font = `${i ? 400 : 600} ${min(line * (i ? 0.62 : 1), (1.6 * across) / it.length).toFixed(1)}px ${SANS}`;
    c.fillStyle = i === 1 ? theme.ink : theme.strong;
    c.fillText(it, middle, space.y + 0.12 * space.h + (1.45 + 1.2 * i) * line);
  });
  c.textAlign = "left";
}
function wrap(c, text, wide) {
  const lines = [""];
  for (const word of text.split(" ")) {
    const longer = `${lines.at(-1)} ${word}`.trim();
    if (c.measureText(longer).width > wide && lines.at(-1)) lines.push(word);
    else lines[lines.length - 1] = longer;
  }
  return lines;
}

// --- words --------------------------------------------------------------------------------------------------------------------------------
const name = (z) => ELEMENTS[z - 1][1].toLowerCase();
const capital = (text) => text[0].toUpperCase() + text.slice(1);
/** How a game that is over compares with those before it. */
const standing = ({ z, mark }) => (z > mark ? "a new record" : z === mark ? "as far as the record" : `record ${mark}`);
/** One line on what has just happened. */
export function message({ z, last, show, over, started, levels, mark }, { rule, clock: by, cost: seconds = TIME.slip }) {
  if (show && over) return `The whole table: ${z} elements, each with one electron more.`;
  if (!last && !show && mark && mark < RULES[rule].last) return `The record is ${name(mark)}, element ${mark}. Press the lowest level that has room.`;
  if (!last) return show ? "An empty atom, with a place for every state." : `Press the lowest level that has room.${by === "race" && !started ? " The clock starts with your first electron." : ""}`;
  const cost = by === "race" && !show && seconds ? ` ${seconds} s lost.` : "";
  const { what, key, tried, from, lost, taken } = last;
  if (what === "full") return `${key} is full: ${SHELLS[key].room} states, ${SHELLS[key].room} electrons. No two can share one.${cost}`;
  if (what === "low") return `${taken ? "Too low: every state down here is taken" : "Too low: an atom has no state below 1s"}, so it comes back out.${cost}`;
  if (what === "fell") return `Too high: it falls ${tried ? `from ${tried} ` : ""}to ${key} and gives off light: ${volts(lost)}, ${lightName(lost)}.${cost}`;
  const it = capital(name(z));
  const seen = z < 103 ? " That is measured." : "";
  if (rule === "shared") return `${it}: nothing keeps an electron out of 1s, so no level ever fills.`;
  if (what === "near") return `${it}: in nature this one goes to ${key}, not ${tried}. The sums here miss that.`;
  if (from) return `${it}: one ${from} electron moves over to ${key} as well.${seen}`;
  if (rule === "real" && z > 2 && SHELLS[key].l !== place(rule, z).l) {
    return SHELLS[key].l ? `${it}: this one goes to ${key}, out of the regular order.${seen}` : `${it}: ${key} still had a place, and this one takes it.`;
  }
  if (closes(rule, z)) return `${it}: the row is full. The next electron has to start a new one.`;
  if (rule === "real" && SHELLS[key].l === 0 && levels.find((o) => o.key === key).count === 1) {
    if (z === 1) return `Hydrogen: one electron, in the lowest state there is.`;
    return z === 3 ? "Lithium: 1s was full, so this one is in 2s, further out." : `${it}: one electron outside a full row, like ${name(z - gapAbove(z))} above it.`;
  }
  const left = SHELLS[key].room - levels.find((o) => o.key === key).count;
  return `${it}: ${left ? `${key} has room for ${left} more.` : `${key} is full.`}`;
}
/** How many elements lie between an alkali metal and the one above it. */
const gapAbove = (z) => ({ 11: 8, 19: 8, 37: 18, 55: 18, 87: 32 })[z];

function story(frame, params) {
  const { z, show, over, slips } = frame;
  if (over && !show) return `You reached ${name(z)}, element ${z}, with ${slips} ${slips === 1 ? "slip" : "slips"}: ${standing(frame)}. Press the picture to play again.`;
  return message(frame, params);
}

/** What it takes to pull one electron off, for each element so far. */
function bars(c, { frame: { z }, params: { rule }, theme, w, h }) {
  const base = h - 4;
  polyline(c, [[0, base], [w, base]], theme.rule, 1);
  const wide = w / IONISATION.length;
  IONISATION.forEach((v, i) => {
    const on = i < z && rule === "real";
    c.fillStyle = on ? (closes("real", i + 1) ? theme.strong : theme.bar) : theme.line;
    const tall = on ? (v / 26) * (base - 14) : 1;
    c.fillRect(i * wide + 0.15 * wide, base - tall, 0.7 * wide, tall);
    if (!on || !closes("real", i + 1) || i + 1 > IONISATION.length) return;
    c.fillStyle = theme.ink;
    c.font = `10.5px ${SANS}`;
    c.textAlign = i < 3 ? "left" : "center";
    c.fillText(ELEMENTS[i][0], (i + (i < 3 ? 0 : 0.5)) * wide, base - tall - 4);
  });
}

/** On the site, below the picture: keeps the records in this browser from one visit to the next, says what they are, and can clear them. */
function keeper(view, parent) {
  const slot = "qmkit-periodic-records";
  let kept = {};
  try {
    for (const [key, z] of Object.entries(JSON.parse(localStorage.getItem(slot)) ?? {})) if (Number.isInteger(z) && z > 0 && z <= ELEMENTS.length) kept[key] = z;
  } catch { /* nothing can be kept here, so records last as long as the page */ }
  const save = () => {
    try {
      localStorage.setItem(slot, JSON.stringify(kept));
    } catch { /* as above */ }
  };
  const words = Object.assign(document.createElement("p"), { className: "key" });
  const clear = Object.assign(document.createElement("button"), { type: "button", textContent: "Clear the records" });
  parent.append(words, clear);
  let clearing = false;
  const show = () => {
    const { rule, clock: by, seconds, cost } = view.params;
    const best = kept[gameOf(view.params)];
    const { params } = view.demo;
    const game = `${params.rule.text(rule)}, ${by === "race" ? `${seconds} seconds${cost === TIME.slip ? "" : `, ${cost} for a slip`}` : params.clock.text(by)}`;
    words.textContent = best ? `Furthest on this device (${game}): ${name(best)}, element ${best} of ${RULES[rule].last}. Outlines in the table show how far that is.` : `No record on this device yet (${game}).`;
    clear.hidden = !Object.keys(kept).length;
  };
  clear.addEventListener("click", async () => {
    if (!confirm("Clear the records on this device?")) return;
    [kept, clearing] = [{}, true]; // frames from before still have the old ones
    save();
    show();
    view.act("forget");
    await view.settled();
    clearing = false;
  });
  if (Object.keys(kept).length) view.act("recall", kept);
  view.on("frame", () => {
    if (clearing) return;
    const { records } = view.shown.frame;
    const further = Object.entries(records).filter(([key, z]) => z > (kept[key] ?? 0));
    if (further.length) {
      kept = { ...kept, ...Object.fromEntries(further) };
      save();
    }
    show();
  });
  show();
}

export default define({
  name: "periodic",
  title: "Build the periodic table",
  tab: "Periodic table",
  shape: "full",
  kind: "games",
  line: "Add electrons, no two in the same state, and the table takes shape by itself.",
  thumb: { from: 0.2, to: 18, seconds: 9, width: 560 },
  params: {
    rule: choice("Electrons", [["real", "Real"], ["alone", "No repulsion"], ["shared", "No exclusion"]], "real"),
    clock: choice("Time", [["race", "Against the clock"], ["calm", "No clock"]], "race"),
    seconds: range("Seconds in a race", [20, 300, 10], TIME.race, { advanced: true, off: calm, note: "Each length has a record of its own." }),
    cost: range("Seconds that a slip costs", [0, 10, 1], TIME.slip, { advanced: true, off: calm }),
  },
  modes: "rule",
  clock: { unit: "s", step: 0.5, most: 0.1, pace: () => 1 },
  still: 12.5,
  heavy: true, // a new element is a new atom to work out
  backends: ["js"], // none of its work is the library's
  simulate: (params) => new Periodic(params),
  readings: ({ z, left, slips, best }) => ({ elements: z, left, slips, best }),
  tools: keeper,
  again: { label: "New game", act: "begin", play: true },
  pictures: {
    stage: canvas(draw, {
      hand,
      hint: "Press a level to let the electron go there.",
      label: "Above, the periodic table so far. Below, the levels that electrons can be in, higher up where they are held less tightly, with a place for each state. Press a level to let an electron go there, or drag one to any height and let go. With the keyboard, S, P, D and F choose the lowest level of that kind with room, arrow keys choose any level, and Enter lets go.",
    }),
    chart: canvas(bars, { label: "The energy that it takes to pull one electron off each element so far. It peaks where a row of the table ends" }),
  },
  sound: {
    says: "Each electron sounds as it settles, deeper the more tightly its level holds it. One that falls gives a note that slides down, from further up the more energy it loses as light. A low knock is one that was turned away. When a row of the table is full there is a chord.",
    hear: ({ frame, params: { rule } }, { frame: was }) => {
      const { z, slips, last, levels, key } = frame;
      if (z === was.z && slips > was.slips) return [{ body: "knock", pitch: 130, seconds: 0.3, loud: 0.36 }];
      if (z <= was.z || !key) return [];
      const it = levels.find((level) => level.key === key);
      const pitch = 880 * 2 ** (-2.6 * (rule === "alone" ? lone(it.was / z ** 2) : depth(it.was)));
      const fell = last.what === "fell" && last.lost > 0;
      const out = [fell ? { pitch: pitch * 2 ** min(1 + 0.6 * log10(1 + last.lost), 3), to: pitch, seconds: 0.55, loud: 0.18 } : { pitch, seconds: 0.3, loud: 0.18 }];
      return closes(rule, z) ? [...out, ...[262, 330, 392, 523].map((f) => ({ pitch: f, seconds: 1.1, loud: 0.11, after: 0.08 }))] : out;
    },
  },
  words: [
    "Each electron needs a state of its own. Press the lowest level that has room, and the atom becomes the next element. A full level turns the electron away. Let go anywhere higher, also between levels, it falls, and gives off light: the further it falls, the stronger.",
    STORY,
    "The rows and blocks of the table are the levels filling up: 2 states in $s$, 6 in $p$, 10 in $d$ and 14 in $f$. With the buttons along the top you can switch off what makes it so, and see what is left.",
  ],
  tell: (frame, params) => {
    const { z, config, best, size: across } = frame;
    const { rule } = params;
    const energy = rule === "real" ? IONISATION[z - 1] : null;
    return {
      story: story(frame, params),
      figure: [String(z), z === 1 ? "element" : "elements"],
      key: "Columns: the energy that takes one electron away, as measured, up to hassium. It is highest where a row ends and lowest where the next begins.",
      rows: [
        ["Electrons", z ? (rule === "shared" ? `1s, ${z} times` : written(rule, z, config)) : "–"],
        ["To pull one off", energy ? `${energy.toFixed(2)} eV` : "–"],
        ["Half of the newest lies within", z ? `${across.toPrecision(2)} Å` : "–"],
        ["Record", best ? `${name(best)}, ${best}` : "–"],
      ],
    };
  },
  leavesOut: "Relativity, which counts most in the heaviest atoms, and the way that electrons avoid each other beyond an average field. So the order comes out wrong for nine elements, and there the table goes by what is measured.",
  notes: [
    ["What comes from quantum mechanics alone", "An electron in an atom has a shape and a spin. There is 1 shape of kind $s$, 3 of $p$, 5 of $d$ and 7 of $f$, and each comes with 2 spins: 2, 6, 10 and 14 states. No two electrons can be in the same one. That is Pauli's exclusion principle, and the widths of the table's blocks follow from it."],
    ["What needs the other electrons", "In hydrogen 2s and 2p have the same energy, and so have 3s, 3p and 3d. With no repulsion between electrons every atom would be like that, and rows would be 2, 8, 18 and 32 long: try it, and fill the levels of a row in any order you like. In a real atom the inner electrons hide part of the nucleus. An $s$ electron spends some time inside them, close to the nucleus, so it is held more tightly. That is why 4s fills before 3d, and why the real rows are 2, 8, 8, 18, 18, 32 and 32 long."],
    ["How the levels are worked out", "For each new element, the electrons that are already there are worked out together with the field that they make, and the picture shows how tightly that field would hold one more. Exchange is taken as in an even gas of electrons. No number is fitted, and relativity is left out. The lowest level with room is then the right one for 109 of the 118 elements. It is wrong for Mn, Tc, La, Gd, Ra, Ac, Th, Cm and Lr."],
    ["What is measured", "Which levels the atoms really fill is taken from the list of ground states of the National Institute of Standards and Technology (doi:10.18434/T42P4C), and the table always goes by that. Where the sums say otherwise, the game lets you go by either. A dot marks the 20 elements that do not follow the regular order, such as chromium and copper, where a 4s electron moves over to 3d. For the heaviest atoms the list rests on calculation, and it ends at hassium. The ten elements after that are given the regular order here."],
    ["What the picture shows", "Heights are energies, on a scale that is squeezed more and more towards the bottom. Without repulsion they are divided by $Z^2$. The two round pictures have the same scale, which is squeezed too: twice as far from the middle is four times the distance, and the edge is at 4.8 Å. On the left is the whole atom, and on the right the shape of the newest electron, with one colour for each sign of its wave. A level takes spins that point up first, one for each shape. Real atoms do that too (Hund's rule), but the sums here cannot tell."],
    ["What light it gives off", "An electron let go between two levels is in neither of them. It has the energy of that height, but no state to stay in, so it ends in the lowest one with room, and what is left over leaves as light. The number beside the flash is that energy. The sums here hold an electron too tightly, so they only say how much of the way down it falls. The whole way, from outside, is the measured energy that pulls it off again. So helium's fall from 2p to 1s gives 21.6 eV, and 21.2 eV is measured. After hassium nothing is measured, and the sums stand alone. The wave is brighter, reaches further and has its crests closer together the larger the energy is, though not to scale: real light of 2 eV is 620 nm from crest to crest, thousands of times the width of an atom. It is coloured where the eye would see it, from 1.65 to 3.26 eV. A real atom often gets there in several steps, with a photon for each. Here they are drawn as one."],
    ["The record", "Outlines in the table show the elements that have been reached before, and the record is the furthest. There is one for each kind of electron, with the clock and without. On this site your browser remembers them. They are not sent anywhere."],
    ["If electrons could share a state", "Then every electron would drop to 1s, as helium-4 atoms can all drop to the lowest state of a trap. There would be no rows and no columns, and no chemistry like ours. Heavier atoms would even be smaller: watch the atom shrink. The room that matter takes up is owed to the exclusion principle."],
    ["Where things go in the table", "This is the long form, which has the $f$ block in its place. Lutetium stands under yttrium, as some tables have it, because it is the 1st of its row's $d$ block by count. By the same count helium would stand over beryllium. It is put at the other end, with the elements whose row is full."],
  ],
});
