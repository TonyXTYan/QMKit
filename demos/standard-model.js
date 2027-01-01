// The Standard Model as a set of parts: seventeen particles, the vertices where they meet, and what the diagrams made of those add up to. Diagrams are put together by hand in the
// sandbox, and the lab works out the amplitude of each. The physics is in demos/parts/: standard-model.js (particles and vertices), feynman.js (diagrams and amplitudes), diagram-numbers.js
// (what they give for spins that somebody picks), rates.js (loops, hadrons, the Higgs' decays), nucleons.js (protons and neutrons), feynman-sandbox.js (the board) and collisions.js (the processes). standard-model-view.js draws it all.

import { STORY, choice, chosen, define, letters, range, several } from "./kit/define.js";
import { signed } from "./kit/draw.js";
import { gentle } from "./kit/gentle.js";
import { canvas } from "./kit/pictures.js";
import { FERMIONS, MH, MW, MZ, PARTICLES, VERTICES, VEV, kindOf, nameOf, particle, reaction as written, strengthOf, strengths, vertexOf } from "./parts/standard-model.js";
import { CUT, crossSection, endless, fitting, peaked, reactionOf, squared, collide, threshold, total, width } from "./parts/feynman.js";
import { DECAYS, MEASURED, MOMENT, alphaAt, running } from "./parts/rates.js";
import { GOALS, boardFor, counts, cut, goalOf, join, laidOut, moved, reachOut, read, solve, turn, without } from "./parts/feynman-sandbox.js";
import {
  OPAL, PROCESSES, REACTIONS, SHARES, arrowsOf, byAngle, cardsOf, chargeCurve, curves, lightArrows, lightCurve, momentGaps, moment, namesIn, namesOf, rate, ratio, ratioCurves, shareCurves, shifts, titleOf,
} from "./parts/collisions.js";
import { ALL, CLASSICS, LEVELS, STARS, aim, dock, drawnOut, levelOf, rateOf, shareOf, standing, starsFor, starsIn, startOf } from "./parts/diagram-levels.js";
import { handsOf, numberRows, numbersOf, spinWords, spinsOf } from "./parts/diagram-numbers.js";
import { calculators } from "./parts/calculators.js";
import { termsOf } from "./parts/diagram-equation.js";
import { needed } from "./parts/lagrangian.js";
import { termsHand, withTerms } from "./parts/lagrangian-view.js";
import { SCHEMES, tinted } from "./parts/diagram-colours.js";
import { drawKey, geometry, sidesOf, swatch } from "./parts/diagram-picture.js";
import {
  AXIAL, CATCH, EVENTS, GAP, LIFE, MOMENTS, PION, RADIUS, betaAt, betaRate, caught, forms, grain, left, passed, peakOf, quarkLines, quarksOf, reach, reactor, thrown, waterLightYears,
} from "./parts/nucleons.js";
import { nucleons, pressNucleons } from "./parts/nucleon-view.js";
import { gaugeText, loopsFrame, magnetOn, softText, tellLoops, tellMagnet } from "./parts/loops-told.js";
import { loopsSmall, loopsView, pressLoops } from "./parts/loops-view.js";
import { COBALT, COBALT_FASTEST, SCENES, calling, chosenHand, exists, jarlskog, mirrored } from "./parts/handedness.js";
import { handSwatch, mirror, mirrorSmall, percent as part } from "./parts/mirror-view.js";
import { NAMES, chain, chart, climb, coloured, draw, hand, holds, pointed, masses, massOf, ofParticle, smooth, words } from "./parts/standard-model-view.js";

const { PI, abs, hypot, max, min } = Math;
const HBAR = 6.582119569e-25; // GeV s
const three = (v) => (v === 0 ? "0" : abs(v) >= 1000 ? Math.round(v).toLocaleString("en-AU") : String(+v.toPrecision(3)));
const unit = (v, list) => {
  const [size, name] = list.find(([s]) => abs(v) >= s) ?? list.at(-1);
  return `${three(v / size)} ${name}`;
};
/** Picobarns, GeV and seconds as people read them. */
export const amount = (pb) => (abs(pb) >= 1e-9 ? unit(pb, [[1e12, "barn"], [1e9, "mb"], [1e6, "µb"], [1e3, "nb"], [1, "pb"], [1e-3, "fb"], [1e-6, "ab"], [1e-9, "zb"]]) : pb ? "less than 10⁻⁹ pb" : "0");
const capital = (words) => (/^[a-z]{2}/.test(words) ? words[0].toUpperCase() + words.slice(1) : words);
export const energy = (E) => unit(E, [[1e3, "TeV"], [1, "GeV"], [1e-3, "MeV"], [1e-6, "keV"]]);
const raised = (n) => [...String(n)].map((d) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[d] ?? "⁻").join("");
const lasting = (s) => (s < 1e-15 ? `${s.toExponential(1).split("e")[0]} × 10${raised(Math.floor(Math.log10(s)))} s` : unit(s, [[1, "s"], [1e-3, "ms"], [1e-6, "µs"], [1e-9, "ns"], [1e-12, "ps"], [1e-15, "fs"]]));
const percent = (v) => (v === 0 ? "nothing" : v < 1e-4 ? "less than 0.01%" : v < 0.1 ? `${(100 * v).toPrecision(2)}%` : v < 10 ? `${Math.round(100 * v)}%` : `${three(v)} times as much`);
const list = (names) => (names.length < 2 ? names.join("") : `${names.slice(0, -1).join(", ")} and ${names.at(-1)}`);

// --- the sandbox ----------------------------------------------------------------------------------------------------------------
const numbers = new Map();
/** What a reaction's diagrams come to at one energy, as a table over them: a cross section in pb, or the width of a decay in GeV. */
export function worth(reaction, E) {
  const name = `${reaction.ins} ${reaction.outs} ${E}`;
  if (!numbers.has(name)) {
    if (numbers.size > 400) numbers.clear(); // a slider leaves many behind
    const { ins, outs } = reaction;
    const k = fitting(reaction, E ?? kindOf(ins[0]).mass, running);
    const at = threshold(reaction);
    if (ins.length === 1) numbers.set(name, outs.length > 3 || (at === kindOf(ins[0]).mass && endless(reaction)) ? null : { width: width(reaction, k) }); // all 0 if it is too light
    else if (outs.length !== 2 || E <= at) numbers.set(name, null);
    else {
      const cut = peaked(reaction, E) ? CUT : 1;
      numbers.set(name, { sigma: crossSection(reaction, E, k, { cut }), cut });
    }
  }
  return numbers.get(name);
}
/**
 * How far some diagrams are from respecting the symmetry behind light or the strong force: the first outer photon or gluon gets its momentum for its polarisation, and what is
 * left of |ℳ|² is measured against what the diagrams give one by one. 0 is as it should be, and null means that there is none to try.
 */
export function gauge(reaction, E, on) {
  const all = [...reaction.ins, ...reaction.outs];
  const at = all.findIndex((c) => c === "A" || c === "g");
  if (at < 0 || !on.some(Boolean) || reaction.ins.length !== 2 || reaction.outs.length !== 2) return null;
  const table = squared(reaction, collide(reaction, E, 1.1), fitting(reaction, E), { pure: at });
  const alone = on.reduce((s, v, i) => s + (v ? table[i * on.length + i] : 0), 0);
  const left = abs(total(table, on));
  const biggest = max(...on.map((_, i) => table[i * on.length + i]));
  return alone < 1e-12 * biggest || !alone ? 0 : left / alone < 1e-9 ? 0 : left / alone;
}
const FREE = { ins: ["e", "e~"], outs: ["u", "g", "u~"] }; // what the free board shows while nobody uses it
const SPREAD = 8; // of how many diagrams at most a free board tells and draws every one
const PER = { come: 0.95, stay: 1.7, rest: 2.6 };
const NOMINAL = [600, 300];

/** One diagram on its way together: its vertices come up from the tray one after the other, and each takes hold of its lines. */
function assembling(board, u) {
  const seen = board.vertices.map((v, i) => {
    const s = min(max((u - i * PER.come) / 0.7, 0), 1);
    const e = s * s * (3 - 2 * s);
    return { ...v, y: 1.25 + (v.y - 1.25) * e, there: s };
  });
  const there = new Set([...board.ports.map((p) => p.id), ...seen.filter((v) => v.there > 0.55).map((v) => v.id)]);
  return {
    ...board, vertices: seen.filter((v) => v.there > 0).map(({ there: _, ...v }) => v),
    joins: board.joins.filter(([a, b]) => there.has(a[0]) && there.has(b[0])),
  };
}
const lasts = (board) => board.vertices.length * PER.come + PER.stay;

export class Model {
  t = 0;
  since = 0; // when this number of loops came up, for the wall of diagrams
  picked = null; // and the one picked there
  won = {}; // the best of each level: { stars, share, name, E }
  used = { terms: [], matter: [] }; // of the Lagrangian, in all that was put together in the sandbox and the levels
  #left = new Map(); // what was done for each process and level that somebody has left, to go on with
  constructor(params) {
    this.params = params;
    this.#open();
  }
  /** What a hand has done on this board, or null. */
  #standing() {
    if (!this.mine && !this.past.length) return null;
    if (this.done && !this.level) this.nextOne(); // a diagram that is found goes to the others before anything else
    const { mine, board, size, found, given, past, next, beam, trace, E } = this; // its size too, because that says which ends come in and which go out
    return board.vertices.length || past.length || found.length ? { mine, board, size, found, given, past, next, ...(this.level && { beam, trace, E }) } : null;
  }
  /** From the start once more. The board that stood there, and what had been found, go into the undo. */
  restart() {
    Object.assign(this, { t: 0, since: 0, picked: null });
    if (!this.levels && this.params.view !== "sandbox") return;
    const was = this.#standing();
    this.#open();
    if (!was) return;
    const { past, next, ...kept } = was;
    Object.assign(this, { past: kept.mine ? [...past, kept] : past, next });
  }
  /** Another process or level, as it was left if it has been open before. */
  #turn() {
    const was = this.#standing();
    if (was) this.#left.set(this.place, was);
    else this.#left.delete(this.place);
    this.#open();
    Object.assign(this, this.#left.get(this.place));
    if (this.level) this.#weigh();
  }
  #open() {
    this.place = this.params.view === "levels" ? `level ${this.params.level}` : `find ${this.params.goal}`;
    const level = this.params.view === "levels" ? levelOf(this.params.level) : null;
    this.levels = Boolean(level);
    this.book = level?.goal ? level : null; // a level out of a textbook is a reaction of the sandbox, with stars
    this.level = this.book ? null : level;
    if (this.level) {
      Object.assign(this, { goal: null, mine: true, beam: 0, board: startOf(this.level, 0), trace: new Map(), found: [], given: [], past: [], note: "", fly: null, done: null, script: null, next: 1, size: NOMINAL });
      this.#weigh();
      return;
    }
    this.goal = goalOf(this.book?.goal ?? this.params.goal);
    this.reaction = reactionOf((this.goal ?? FREE).ins, (this.goal ?? FREE).outs);
    this.boards = this.reaction.diagrams.map((_, i) => laidOut(this.reaction, i));
    Object.assign(this, { mine: Boolean(this.book), board: boardFor(this.goal), found: [], given: [], past: [], note: "", fly: null, done: null, script: null, next: 1, size: NOMINAL });
  }
  set(params, changed = []) {
    this.params = params;
    const { level } = this;
    if (changed.includes("loops") || changed.includes("view")) Object.assign(this, { since: this.t, picked: null });
    if (this.levels !== (params.view === "levels") ? changed.includes("view") : changed.includes(this.levels ? "level" : "goal")) this.#turn();
    else if (level && changed.includes("tune")) this.#weigh();
    return true;
  }
  seek(t) {
    this.t = t;
    if (this.params.view === "loops") return;
    if (this.level) {
      if (this.script && t - this.script.at > lasts(this.script.board) + 1) Object.assign(this, { script: null, note: "That is one that does it. Now you." });
      return;
    }
    if (this.done && t - this.done.at > 1.8) this.nextOne();
    if (this.script && t - this.script.at > lasts(this.boards[this.script.index])) {
      this.given.push(this.script.index);
      this.script = null;
      this.board = boardFor(this.goal);
    }
  }
  advance(by) {
    this.seek(this.t + by);
  }
  // What a hand does. Every step is kept, so that it can be taken back.
  take() {
    if (this.mine) return;
    Object.assign(this, { mine: true, board: boardFor(this.goal), found: [], given: [] });
  }
  #turnTo(board, note = "") {
    this.past.push(this.board);
    Object.assign(this, { board, note });
    const now = termsOf(board);
    this.used = Object.fromEntries(Object.entries(this.used).map(([k, had]) => [k, [...new Set([...had, ...now[k]])]]));
    if (this.level) this.#weigh();
    if (!this.goal) return;
    const is = read(board);
    if (!is.complete) return;
    if (is.index === null) {
      this.note = is.why === "loop" ? "Right at every vertex, but with a loop. Such a diagram is a small correction, and the ones to find here have none." : "This is not one of its diagrams.";
      return;
    }
    if (!this.found.includes(is.index)) {
      this.found.push(is.index);
      this.given = this.given.filter((i) => i !== is.index);
      this.done = { index: is.index, at: this.t };
      if (this.book) {
        const share = this.found.length / this.boards.length;
        if (!(share <= this.won[this.book.id]?.share)) this.won = { ...this.won, [this.book.id]: { stars: starsIn(this.book.id, share), share, name: `${this.found.length} of ${this.boards.length}`, E: null } };
      }
    } else this.note = "You have this one already. Move its vertices about as you like: it stays the same diagram.";
  }
  /** What the board of a level comes to: how it stands, its rate at this energy, and the stars for that. */
  #weigh() {
    const { level } = this;
    const before = this.is?.state === "made" ? this.is.name : null;
    this.is = standing(this.board, level);
    if (this.is.state !== "made") {
      this.done = null;
      return;
    }
    const { ins, outs, name } = this.is;
    if (name !== before) this.done = { at: this.t };
    const E = level.span ? min(max(this.params.tune, level.span[0]), level.span[1]) : null;
    const at = (e) => rateOf(ins, outs, e);
    const rate = at(E);
    const seen = this.trace.get(name) ?? new Map();
    if (E === null) seen.set(0, rate);
    else {
      // What lies between the last energy and this one has been swept over, so it shows too.
      const from = seen.size && name === before ? this.E : E;
      const n = min(Math.ceil((60 * abs(Math.log(E / from))) / Math.log(level.span[1] / level.span[0])), 60);
      for (let i = 0; i <= n; i++) {
        const e = i === n ? E : from * (E / from) ** (i / n);
        seen.set(e, at(e));
      }
    }
    this.trace.set(name, seen);
    this.E = E;
    const share = shareOf(level, rate);
    const stars = starsFor(share);
    Object.assign(this.is, { rate, share, stars, E });
    if (rate > 0 && !(share <= this.won[level.id]?.share)) this.won = { ...this.won, [level.id]: { stars, share, name, E } };
  }
  /** Something else comes in. The diagram stays if it can. */
  feed(i) {
    if (!this.level?.from[i] || i === this.beam) return;
    const { ports } = startOf(this.level, i);
    const kept = { ...this.board, ports };
    const same = ports.length === this.board.ports.length;
    const free = { ...kept, pins: {} };
    const board = same && this.board.vertices.length && solve(kept) ? kept : same && this.board.vertices.length && solve(free) ? aim(free, this.level) : startOf(this.level, i);
    Object.assign(this, { beam: i, past: [], script: null });
    this.#turnTo(board, this.board.vertices.length && !board.vertices.length ? "These two cannot go in there, so the board is empty again." : "");
    this.past = [];
  }
  pick(i) {
    this.picked = i;
  }
  recall(won) {
    this.won = { ...Object.fromEntries(Object.entries(won).filter(([id]) => ALL.some((l) => l.id === id))), ...this.won };
  }
  forget() {
    this.won = {};
  }
  nextOne() {
    Object.assign(this, { done: null, board: boardFor(this.goal), past: [], note: "" });
  }
  put(kind, x, y, size = NOMINAL) {
    this.take();
    this.size = size;
    const id = `v${this.next++}`;
    const next = { ...this.board, vertices: [...this.board.vertices, { id, kind, x, y }] };
    const out = this.level ? dock(next, id, size, this.level) : reachOut(next, id, size);
    if (out.why) Object.assign(this, { note: out.why, fly: { kind, x, y, at: this.t } });
    else this.#turnTo(out.board);
  }
  move(id, x, y, size = NOMINAL) {
    this.size = size;
    const alone = !this.board.joins.some((j) => j.some(([other]) => other === id));
    const board = moved(this.board, id, x, y);
    this.#turnTo(alone ? reachOut(board, id, size).board : board, this.level ? "" : this.note);
  }
  remove(id) {
    this.#turnTo(without(this.board, id));
  }
  /** Joins a loose end to another, or to whichever line of a vertex takes it. */
  join(end, to) {
    const ends = typeof to === "string" ? vertexOf(this.board.vertices.find((v) => v.id === to).kind).legs.map((_, i) => [to, i]).filter((e) => !this.board.joins.some((j) => j.some((o) => o.join() === e.join()))) : [to];
    const tries = ends.map((e) => join(this.board, end, e));
    const good = tries.find((o) => o.board);
    if (good) this.#turnTo(this.level ? aim(good.board, this.level) : good.board);
    else this.note = tries[0]?.why ?? "That vertex has no line left.";
  }
  cut(n) {
    this.#turnTo(cut(this.board, n), "Cut. Pull the loose ends to where they should go.");
  }
  turn(end) {
    if (!this.goal) this.#turnTo(turn(this.board, end));
  }
  back() {
    if (!this.past.length) return;
    const was = this.past.pop(); // a board, or all that stood there before a start once more
    Object.assign(this, was.board ? was : { board: was }, { note: "", done: null });
    if (this.level) this.#weigh();
  }
  clear() {
    this.take();
    this.#turnTo(this.level ? startOf(this.level, this.beam) : boardFor(this.goal));
  }
  show() {
    if (this.level) {
      const { from, best: [ins, outs], parts } = this.level;
      const reaction = reactionOf(ins, outs);
      const index = reaction.diagrams.findIndex((d) => !parts || d.vertices.every((v) => parts.includes(v)));
      this.feed(from.findIndex((b) => b.join() === ins.join()));
      this.clear();
      Object.assign(this, { script: { board: laidOut(reaction, index), at: this.t }, note: "", past: [] });
      return;
    }
    this.take();
    const left = this.boards.findIndex((_, i) => !this.found.includes(i) && !this.given.includes(i));
    if (left < 0 || !this.goal) return;
    Object.assign(this, { script: { index: left, at: this.t }, done: null, note: "", past: [] });
  }
  /** The show while nobody plays: all diagrams of the reaction, one after the other. */
  get #show() {
    const each = this.boards.map(lasts);
    const round = each.reduce((a, b) => a + b, 0) + PER.rest;
    let u = this.t % round;
    for (let i = 0; i < each.length; i++) {
      if (u < each[i]) return { index: i, board: assembling(this.boards[i], u), found: this.boards.map((_, k) => k).slice(0, u > each[i] - PER.stay + 0.6 ? i + 1 : i), done: u > each[i] - PER.stay + 0.6 ? { index: i, at: this.t - (u - each[i] + PER.stay - 0.6) } : null };
      u -= each[i];
    }
    return { index: this.boards.length - 1, board: this.boards.at(-1), found: this.boards.map((_, k) => k), done: null };
  }
  #sandbox() {
    const shown = this.mine ? null : this.#show;
    const board = shown?.board ?? (this.script ? assembling(this.boards[this.script.index], this.t - this.script.at) : this.board);
    const free = !this.goal;
    const sides = free && this.mine ? sidesOf(geometry(board, [0, 0, this.size[0] + 68, this.size[1]])) : null;
    const is = !free ? null : this.mine ? read(board, ([id, i]) => sides[`${id}:${i}`]) : { ...counts(this.boards[shown.index]), ...FREE, complete: true, reaction: this.reaction, index: shown.index };
    if (is) {
      is.of = is.reaction?.diagrams.length ?? 0;
      is.magnet = this.mine && is.why === "loop" ? magnetOn(board) : null;
      delete is.reaction;
    }
    const { total: E, angle, spins } = this.params;
    const whole = !free || typeof is.index === "number";
    const [ins, outs] = free ? [is.ins, is.outs] : [this.goal.ins, this.goal.outs];
    const numbers = whole ? numbersOf(ins, outs, this.book ? { E: this.goal.E } : { E, angle: (angle * PI) / 180, spins }) : null;
    const unmade = shown && !shown.done && shown.found.length < this.boards.length; // the lab is still putting this one together
    const here = numbers ? (free ? (unmade ? null : is.index) : (shown?.done ?? this.done)?.index) : null;
    return {
      equation: this.params.equation === "on", used: this.used,
      board, sides, is, title: free ? "" : written(this.goal.ins, this.goal.outs), slots: free ? 0 : this.boards.length, stamps: free ? [] : this.boards, found: free ? [] : shown?.found ?? this.found, given: this.given, done: free ? null : shown?.done ?? this.done,
      numbers, codes: whole ? [...ins, ...outs] : null, of: whole ? ins.length : 0, here: here ?? null,
      ...(this.book ? { book: { index: ALL.indexOf(this.book) + 1, id: this.book.id, name: this.book.name }, won: this.won[this.book.id] ?? null, all: this.won, stars: starsIn(this.book.id, this.found.length / this.boards.length) } : {}),
      mine: this.mine, note: this.mine ? this.note : "", fly: this.fly, showing: Boolean(this.script), back: this.past.length > 0,
    };
  }
  #level() {
    const { level, board, is, beam } = this;
    const i = ALL.indexOf(level);
    const ready = is.outs && is.state !== "one";
    let shown = null;
    if (this.script) shown = assembling(this.script.board, this.t - this.script.at);
    else if (ready) shown = drawnOut(board, Object.fromEntries(geometry(board, [0, 0, this.size[0] + 68, this.size[1]]).ends.map((e) => [e.end.join(":"), e.tip[1]])));
    const { state, rate = 0, share = 0, stars = 0, ins, outs, name = null, index = null, E = null } = is;
    return {
      equation: this.params.equation === "on", used: this.used,
      level: { index: i + 1, id: level.id, name: level.name }, target: level.show ?? (level.make === "W" ? "W+" : level.make), twice: Boolean(level.twice), beams: level.from, beam, parts: level.parts, steps: STARS, slots: 0, stamps: [], found: [], given: [],
      board, shown, sides: null, state: this.script ? "shown" : state, ins, outs, name, index, E, rate, share, stars, read: rate ? rateIn(level, rate) : "Not enough energy",
      won: this.won[level.id] ?? null, all: this.won, trace: [...this.trace].map(([n, seen]) => [n, [...seen].sort((a, b) => a[0] - b[0])]),
      mine: true, note: this.note, fly: this.fly, done: this.done, showing: Boolean(this.script), back: this.past.length > 0,
    };
  }
  frame() {
    const { view, vertex, matter } = this.params;
    if (this.level) return this.#level();
    if (this.book || view === "sandbox") return this.#sandbox();
    const frame = view === "processes" ? process(this.params) : view === "nucleons" ? nucleon(this.params) : view === "loops" ? loopsFrame(this.params, max(this.t - this.since, 0), this.picked) : view === "vertices" ? { line: lineOf(vertex, matter) } : view === "mirror" ? mirrored(this.params) : {};
    return this.params.equation === "on" ? { ...frame, lagrangian: needed(this.params, frame, NAMES) } : frame;
  }
}
const rateIn = (level, v) => (level.span ? amount(v) : `once in ${lasting(HBAR / v)}`);
/** The lines of a vertex, with a kind of matter in it if it takes that. */
const lineOf = (id, matter) => vertexOf(id).lines.find((l) => l[0] === matter) ?? vertexOf(id).lines.find((l) => l.some((c) => kindOf(c).id === matter)) ?? vertexOf(id).lines.find((l) => l[0] === "e" || l[0] === "u") ?? vertexOf(id).lines[0];

// --- the processes --------------------------------------------------------------------------------------------------------------
const plainest = (points) => [Math.min(...points), Math.max(...points)];
/** What the second view shows of a process: cards with diagrams, a chart, and, for diagrams without loops, the arrows. */
function process(p) {
  const id = p.process;
  const cards = cardsOf(id);
  const names = namesOf(id);
  const picked = chosen(p.diagrams).map(Number);
  const on = cards.map((_, i) => (id === "moment" ? i < p.loops : picked.includes(i + 1)));
  const heading = { charge: "What the photon turns into on its way", moment: "One diagram for each number of loops", photons: "What goes round the loop", decays: "Ways to fall apart" }[id] ?? titleOf(id);
  const base = { id, cards, names, on, switches: true, heading, captions: null, arrows: null };
  if (REACTIONS[id]) {
    const x = id === "compton" ? p.light : p.energy;
    const it = rate(id, x, on);
    const theta = (p.angle * PI) / 180;
    return {
      ...base, x, ...it, told: REACTIONS[id].told, arrows: arrowsOf(id, x, theta), part: on.every(Boolean) ? null : it.value / it.whole,
    };
  }
  if (id === "hadrons") {
    const it = ratio(p.energy, on);
    return { ...base, x: p.energy, ...it };
  }
  if (id === "charge") {
    const parts = shifts(p.carries);
    return { ...base, x: p.carries, value: 1 / alphaAt(p.carries, on), parts };
  }
  if (id === "moment") {
    const value = moment(p.loops);
    return { ...base, value, gap: value - MEASURED[0], captions: MOMENT.map(([, n], i) => (i ? `1 of ${n.toLocaleString("en-AU")}` : "the only one")) };
  }
  if (id === "photons") {
    const arrows = lightArrows(p.higgs);
    const sum = arrows.reduce((s, a, i) => (on[i] ? [s[0] + a[0], s[1] + a[1]] : s), [0, 0]);
    const curve = lightCurve(on);
    return { ...base, captions: names, x: p.higgs, arrows, sum, told: null, value: at(curve, p.higgs), whole: at(lightCurve(on.map(() => true)), p.higgs), alone: arrows.map((_, i) => at(lightCurve(on.map((__, k) => k === i)), p.higgs)) };
  }
  const shares = shareCurves().map((points) => at(points, p.higgs));
  return { ...base, x: p.higgs, shares, captions: names };
}
/** A curve's value between its points. */
function at(points, x) {
  const i = Math.min(Math.max(points.findIndex(([a]) => a >= x), 1), points.length - 1);
  const [[a, u], [b, v]] = [points[i - 1], points[i]];
  return u + ((v - u) * (x - a)) / (b - a || 1);
}

// --- protons and neutrons -------------------------------------------------------------------------------------------------------
/** What a picture of three quark lines shows, and the numbers with it. */
function nucleon({ event, gap, axial, neutrino, beam, angle, target, struck, carrier }) {
  const base = { event, quarks: quarkLines(event, { struck, target }) };
  if (event === "beta") {
    const each = betaRate(gap, axial);
    return { ...base, rate: each, life: each ? 1 / each : null, top: max(gap - 1e3 * particle("e").mass, 0) };
  }
  if (event === "catch") return { ...base, area: caught(neutrino, axial), water: neutrino > CATCH ? waterLightYears(caught(neutrino, axial)) : null };
  if (event === "hit") {
    const theta = (angle * PI) / 180;
    const { Q2, keeps } = passed(beam, theta);
    const charges = quarksOf(target).map((q) => particle(q).Q);
    return { ...base, rate: thrown(beam, theta, target), point: thrown(beam, theta, "point"), Q2, keeps, grain: grain(Q2), charge: forms(Q2, target).charge, charges, sum: charges.reduce((a, b) => a + b, 0) };
  }
  return { ...base, reach: reach(carrier) };
}
/** Many points of a curve. */
const curve = (f, from, to, n = 160) => Array.from({ length: n + 1 }, (_, i) => from + ((to - from) * i) / n).map((x) => [x, f(x)]);
const tens = (from, to) => Array.from({ length: to - from + 1 }, (_, i) => 10 ** (from + i));
function nucleonChart(c, box, theme, f, p) {
  if (f.event === "beta") {
    const to = max(1, 1.12 * f.top);
    const at = (T) => (f.rate ? betaAt(T, p.gap, p.axial) / f.rate : 0);
    const [, high] = f.rate ? peakOf(at, 0, f.top) : [0, 1];
    chart(c, box, theme, {
      x: { from: 0, to, name: "energy of the electron (MeV)" }, y: { from: 0, to: 1.25 * high, name: "electrons per MeV" },
      curves: [{ points: f.rate ? curve(at, 0, f.top) : [], colour: theme.strong, width: 2.4, name: "electrons" }, { points: [[f.top, 0], [f.top, 1.05 * high]], colour: theme.soft, width: 1.5, dash: [5, 4], name: "if there were no neutrino" }],
    });
  } else if (f.event === "catch") {
    const [low, high] = [1.5, 9];
    const whole = (g) => {
      const [, top] = peakOf(g, CATCH, high);
      return curve((E) => g(E) / top, low, high).filter(([E]) => E >= CATCH);
    };
    const area = (E) => caught(E, p.axial);
    const top = area(high);
    chart(c, box, theme, {
      x: { from: low, to: high, name: "energy of the antineutrino (MeV)" }, y: { from: 0, to: 1.2, name: "share of the highest" },
      curves: [
        { points: whole((E) => reactor(E) * area(E)), colour: theme.strong, width: 2.6, name: "caught" }, { points: curve((E) => reactor(E) / reactor(CATCH), CATCH, high), colour: theme.soft, width: 1.5, dash: [5, 4], name: "sent by a reactor" },
        { points: curve((E) => area(E) / top, CATCH, high), colour: theme.bar, width: 1.5, name: "chance" },
      ], mark: p.neutrino, value: area(p.neutrino) / top,
    });
  } else if (f.event === "hit") {
    const at = (who) => curve((deg) => thrown(p.beam, (deg * PI) / 180, who), 8, 175, 90);
    const lines = { point: at("point"), p: at("p"), n: at("n") };
    const all = Object.values(lines).flat().map(([, v]) => v);
    chart(c, box, theme, {
      x: { from: 0, to: 180, name: "angle at which the electron leaves", ticks: [0, 45, 90, 135, 180].map((v) => [v, `${v}°`]) },
      y: { from: 10 ** Math.floor(Math.log10(min(...all))), to: 10 ** Math.ceil(Math.log10(max(...all))), log: true, name: "dσ/dΩ (barn)" },
      curves: [{ points: lines.point, colour: theme.soft, width: 1.5, dash: [5, 4], name: "a point with this charge" }, { points: lines[p.target === "p" ? "n" : "p"], colour: theme.line, width: 1.5 }, { points: lines[p.target], colour: theme.strong, width: 2.4, name: p.target === "p" ? "proton" : "neutron" }],
      mark: p.angle, value: f.rate,
    });
  } else {
    chart(c, box, theme, {
      x: { from: 0, to: 5, name: "distance between the two (fm)" }, y: { from: 0, to: 1.15, name: "what is left of the pull" },
      curves: [{ points: [[0, 1], [5, 1]], colour: theme.soft, width: 1.5, dash: [5, 4], name: "without mass, like light" }, { points: curve((r) => left(r, PION), 0, 5), colour: theme.bar, width: 1.4, name: abs(p.carrier - PION) > 1 ? "a pion" : null }, { points: curve((r) => left(r, p.carrier), 0, 5), colour: theme.strong, width: 2.4, name: `with ${energy(p.carrier * 1e-3)}` }],
      mark: min(f.reach, 5), value: f.reach > 5 ? null : Math.exp(-1),
    });
  }
}
/** The small chart: how long a neutron lasts for each difference in mass, or how the charges of three quarks add up. */
function nucleonSmall(c, { frame: f, params: p, w, h, theme }) {
  if (f.event === "hit") return chain(c, [6, 6, w - 12, h - 12], { arrows: f.charges.map((q) => [q, 0]), names: quarksOf(p.target).map((q) => `${q} ${signedThird(particle(q).Q)}`), on: [true, true, true] }, theme, { title: false });
  if (f.event !== "beta") return drawKey(c, w, h, theme);
  const [from, to] = [0.55, 3];
  const X = (v) => 10 + ((v - from) / (to - from)) * (w - 20);
  const Y = (life) => 8 + ((9 - Math.log10(life)) / 9) * (h - 30);
  for (const [life, name] of [[60, "a minute"], [86400, "a day"], [3.156e7, "a year"]]) {
    c.fillStyle = theme.line;
    c.fillRect(10, Y(life), w - 20, 1);
    words(c, name, w - 10, Y(life) - 3, theme.soft, { size: 10, align: "right" });
  }
  c.beginPath();
  curve((v) => 1 / betaRate(v, p.axial), from, to, 60).forEach(([v, life], i) => c[i ? "lineTo" : "moveTo"](X(v), Y(life)));
  c.strokeStyle = theme.strong;
  c.lineWidth = 2;
  c.stroke();
  if (f.life && p.gap >= from) {
    c.beginPath();
    c.arc(X(p.gap), Y(f.life), 4.5, 0, 2 * PI);
    c.fillStyle = theme.strong;
    c.fill();
  }
  words(c, "how long it lasts, against how much heavier it is", 10, h - 4, theme.soft, { size: 10.5 });
  return undefined;
}
const signedThird = (q) => `${q > 0 ? "+" : "−"}${Math.round(3 * abs(q))}/3`;
/** A time in the units that people use for it. */
const span = (s) => (s < 120 ? `${three(s)} s` : s < 7200 ? `${three(s / 60)} minutes` : s < 172800 ? `${three(s / 3600)} hours` : s < 6.3e7 ? `${three(s / 86400)} days` : `${three(s / 3.156e7)} years`);
const small = (v) => {
  const n = Math.floor(Math.log10(v));
  return `${(v / 10 ** n).toFixed(2)} × 10${raised(n)}`;
};
function tellNucleon(f, p) {
  if (f.event === "beta") {
    const true1 = abs(p.gap - GAP) < 0.002 && abs(p.axial - AXIAL) < 0.002;
    return {
      story: !f.life ? "Now a neutron is too light to become a proton and an electron. It lasts for ever, and it is hydrogen that would fall apart: its electron and proton would turn into a neutron. There would be no stars like ours and no water."
        : true1 ? "One d quark turns into a u and lets go of a W, which becomes an electron and an antineutrino at once. The other two only watch. The neutron is a little heavier than the proton, by 1.293 MeV, and that little is all there is to share out."
          : `With ${energy(p.gap * 1e-3)} to share out, a neutron would last ${span(f.life)}. The rate goes up with about the fifth power of the energy, so small changes matter: how much helium the Big Bang left depends on it.`,
      figure: [f.life ? span(f.life) : "for ever", "is how long a neutron lasts by itself"], key: "The curve is how the electron comes out. If nothing but an electron and a proton came out, it would always have the energy of the dashed line. That it does not made Pauli think of the neutrino in 1930.",
      rows: [["Measured", `${LIFE[0]} ± ${LIFE[1]} s`], ["Most that an electron gets", f.life ? energy(f.top * 1e-3) : null], ["Strength of the spins, g_A", three(p.axial)]],
    };
  }
  if (f.event === "catch") {
    return {
      story: p.neutrino <= CATCH ? `Below ${three(CATCH)} MeV nothing happens: a neutron and a positron weigh more than what there is.` : "The same vertices as when a neutron falls apart, turned round in time. In 1956 Cowan and Reines saw it next to a reactor, and so found the neutrino. Most of those that are caught have about 4 MeV, because a reactor sends out few faster ones and slower ones are hard to catch.",
      figure: [f.area ? `${small(f.area)} cm²` : "0", `is what a proton shows an antineutrino of ${three(p.neutrino)} MeV`], key: "Move the energy. All three curves are measured against their own highest value here.",
      rows: [["Water that would stop half of them", f.water ? `${three(f.water * Math.LN2)} light years` : null], ["Least energy", `${three(CATCH)} MeV`]],
    };
  }
  if (f.event === "hit") {
    const who = p.target === "p" ? "proton" : "neutron";
    return {
      story: p.target === "p" ? "The photon can go to any of the three quarks, and nature adds the three arrows: ⅔ + ⅔ − ⅓ = 1, the charge of the proton. That holds from far away. The harder the hit, the less often all three stay together, and the curve falls below that of a point. In 1955 Hofstadter saw by this that a proton has a size."
        : "⅔ − ⅓ − ⅓ = 0: from outside, a neutron has no charge. The electron meets it all the same, because the quarks in it go round and make it a magnet. A thing without parts and without charge could not be one.",
      figure: [`${three(f.grain)} fm`, "is how fine this photon can see"], key: "Press a quark to send the photon there. The small chart adds the charges of the three. The faint curve is the other of the two nucleons.",
      rows: [["$d\\sigma/d\\Omega$", amount(f.rate * 1e12)], [`Against a point`, percent(f.rate / f.point)], ["Radius of the proton, measured", `${RADIUS} fm`], [`Magnet of the ${who}, measured`, `${signed(MOMENTS[p.target], 2, "+")} $e\\hbar/2m$`], ["Energy that the electron keeps", percent(f.keeps)]],
    };
  }
  return {
    story: abs(p.carrier - PION) < 2 ? "A u and a d change places, and p and n with them. Between the two it looks as if a pion went across, a u with an anti-d. A pion has mass, so it does not get far. That is why nuclei hold together, and why two of them do not feel each other from further away."
      : p.carrier < 5 ? "Something this light would reach from atom to atom, and all of chemistry would be different." : `If what is passed across had ${energy(p.carrier * 1e-3)}, the pull would reach ${three(f.reach)} fm. In 1935 Yukawa went the other way: from the size of nuclei he got the mass, and the pion was found in 1947.`,
    figure: [`${three(f.reach)} fm`, "is how far the pull reaches"], key: "At the ring, 1/e of the pull is left. Closer than about 1 fm other things are passed across as well, and in the end the two push each other away.",
    rows: [["Mass of the pion", "139.57 MeV"], ["Proton to proton in a nucleus", "about 1.8 fm"]],
  };
}

const RANGE = {
  muons: [1, 5000, "σ (pb)"], bhabha: [10, 50000, "σ (pb), |cos θ| < 0.9"], compton: [0.005, 1, "σ (barn)", 1e-12], pairs: [0.5, 200, "σ (pb)"], bosons: [5, 20000, "σ (pb)"],
};
function against(c, box, theme, id, x, on, { value }) {
  const [from, to, name, by = 1] = RANGE[id];
  const it = curves(id, on);
  const scaled = (points) => smooth(points.map(([a, b]) => [a, b * by]));
  const every = on.every(Boolean);
  const [a, b] = REACTIONS[id].span;
  chart(c, box, theme, {
    x: { from: a, to: b, log: true, plain: true, name: id === "compton" ? "energy of the light (MeV)" : "energy √s (GeV)" }, y: { from, to, log: true, plain: true, name },
    curves: [
      ...it.alone.map((points, i) => ({ points: scaled(points), colour: on[i] ? theme.bar : theme.line, width: 1, name: i ? null : "one alone" })),
      ...(every ? [] : [{ points: scaled(it.whole), colour: theme.soft, width: 1.5, dash: [5, 4], name: "all" }]),
      { points: scaled(it.now), colour: theme.strong, width: 2.4, name: every ? "all together" : "those left in" },
    ],
    dots: id === "pairs" ? OPAL : [], mark: x, value: value * by,
  });
}
function ratioChart(c, box, theme, x, on, { R }) {
  const [both, light, z] = ratioCurves();
  const now = on[0] && on[1] ? both : on[0] ? light : on[1] ? z : [];
  chart(c, box, theme, {
    x: { from: 2, to: 400, log: true, plain: true, name: "energy √s (GeV)" }, y: { from: 0, to: 24, name: "R, hadrons for each pair of muons" },
    curves: [{ points: light, colour: theme.bar, width: 1.2, name: "photon alone" }, { points: now, colour: theme.strong, width: 2.4, name: on.every(Boolean) ? "photon and Z" : null }], mark: x, value: R ?? 0,
  });
}
function chargeChart(c, box, theme, x, on) {
  const every = on.every(Boolean);
  const whole = chargeCurve(on.map(() => true));
  const now = chargeCurve(on);
  chart(c, box, theme, {
    x: { from: 0.0005, to: 1000, log: true, name: "momentum Q that the photon carries (GeV)", ticks: [[1e-3, "1 MeV"], [1e-1, "0.1"], [1, "1 GeV"], [10, "10"], [100, "100"]] }, y: { from: 126, to: 138, name: "1/α" },
    curves: [...(every ? [] : [{ points: whole, colour: theme.soft, dash: [5, 4], width: 1.5, name: "all" }]), { points: now, colour: theme.strong, width: 2.4, name: every ? "with all loops" : "those left in" }],
    dots: [[MZ, 128.95, 0.05]], mark: x, value: at(now, x),
  });
}
function momentChart(c, box, theme, loops) {
  const gaps = momentGaps();
  const { X, Y } = chart(c, box, theme, {
    x: { from: 0.5, to: 5.5, name: "loops counted", ticks: [1, 2, 3, 4, 5].map((n) => [n, String(n)]) }, y: { from: 1e-14, to: 1e-2, log: true, name: "how far off, |theory − measured|" },
    curves: [{ points: gaps, colour: theme.bar, width: 1 }, { points: [[0.5, MEASURED[1]], [5.5, MEASURED[1]]], colour: theme.soft, width: 1.5, dash: [5, 4], name: "error of the measurement" }], dots: gaps.map(([n, v]) => [n, v]),
    mark: loops, value: gaps[loops - 1][1],
  });
  return [X, Y];
}
function lightChart(c, box, theme, x, on) {
  const every = on.every(Boolean);
  const all = lightCurve(on.map(() => true));
  const now = lightCurve(on);
  const keV = (points) => points.map(([a, b]) => [a, b * 1e6]);
  chart(c, box, theme, {
    x: { from: 60, to: 600, log: true, plain: true, name: "mass of the Higgs (GeV)" }, y: { from: 0.1, to: 500, log: true, plain: true, name: "rate Γ(H → γγ) (keV)" },
    curves: [...(every ? [] : [{ points: keV(all), colour: theme.soft, dash: [5, 4], width: 1.5, name: "all" }]), { points: keV(now), colour: theme.strong, width: 2.4, name: every ? "all loops" : "those left in" }], mark: x, value: at(now, x) * 1e6,
  });
}
function shareChart(c, box, theme, x, on) {
  const all = shareCurves();
  chart(c, box, theme, {
    x: { from: 100, to: 200, name: "mass of the Higgs (GeV)" }, y: { from: 1e-3, to: 1.3, log: true, name: "share of its decays", ticks: [[1, "100%"], [0.1, "10%"], [0.01, "1%"], [0.001, "0.1%"]] },
    curves: all.map((points, i) => ({ points, colour: on[i] ? theme.strong : theme.line, width: on[i] ? 1.8 : 1 })), mark: x,
    dots: SHARES.flatMap((s, i) => (s && on[i] ? [[MH, ...s]] : [])),
    names: all.map((points, i) => ({ points, end: [110, 146, 134, 103, 112, 190, 140][i], up: [1, 1, 1, 1, 0, 1, 1][i], colour: on[i] ? theme.ink : theme.rule, name: DECAYS[i][1] })),
  });
}

/** The smaller picture under the large one. */
function second(c, { frame, params, w, h, theme: plain }) {
  const theme = tinted(plain, params.colours);
  if (params.view === "levels" && !frame.book) return climb(c, { frame, params, w, h, theme, level: levelOf(params.level), text: (v) => rateIn(levelOf(params.level), v) });
  if (params.view === "loops") return loopsSmall(c, { frame, params, w, h, theme });
  if (params.view === "nucleons") return nucleonSmall(c, { frame, params, w, h, theme });
  if (params.view === "mirror") return mirrorSmall(c, { frame, params, w, h, theme });
  if (params.view === "particles") return masses(c, { params, w, h, theme });
  if (params.view === "vertices") return drawKey(c, w, h, theme);
  if (DRAWN.includes(params.view)) {
    const { numbers } = frame;
    const on = numbers?.list.map((_, i) => (frame.slots ? frame.found.includes(i) || frame.given.includes(i) : numbers.list.length <= SPREAD));
    return on?.some(Boolean) ? chain(c, [6, 6, w - 12, h - 12], { arrows: numbers.list, names: numbers.names, on }, theme, { title: false, empty: "All of them are 0 for these spins." }) : drawKey(c, w, h, theme);
  }
  if (!REACTIONS[params.process]) return undefined;
  const { x, on } = frame;
  const { now, whole } = byAngle(params.process, x, on);
  const every = on.every(Boolean);
  const top = max(...whole.map((q) => q[1]), 1e-30);
  const steep = top > 30 * min(...whole.map((q) => q[1]));
  const X = (v) => 10 + (v / 180) * (w - 20);
  const low = steep ? min(...whole.map((q) => q[1])) / 2 : 0;
  const Y = (v) => (steep ? h - 18 - (Math.log(max(v, low) / low) / Math.log((1.3 * top) / low)) * (h - 24) : h - 18 - (v / (1.15 * top)) * (h - 24));
  const path = (points, colour, wide, dash = []) => {
    c.beginPath();
    points.forEach(([a, b], i) => c[i ? "lineTo" : "moveTo"](X(a), max(Y(b), 2)));
    c.setLineDash(dash);
    c.strokeStyle = colour;
    c.lineWidth = wide;
    c.stroke();
    c.setLineDash([]);
  };
  path([[0, low], [180, low]], theme.rule, 1);
  path([[params.angle, low], [params.angle, 2 * top]], theme.soft, 1, [3, 4]);
  if (!every) path(whole, theme.soft, 1.5, [5, 4]);
  path(now, theme.strong, 2);
  c.fillStyle = theme.soft;
  for (const [v, s] of [[0, "0°"], [90, "90°"], [180, "180°"]]) {
    c.textAlign = v === 0 ? "left" : v === 90 ? "center" : "right";
    c.fillText(s, v === 0 ? 10 : v === 90 ? w / 2 : w - 10, h - 4);
  }
  c.textAlign = "left";
  return undefined;
}

/** The chart of a process, large. */
function plot(c, box, theme, f, p) {
  const { id, x, on } = f;
  if (REACTIONS[id]) against(c, box, theme, id, x, on, f);
  else ({ hadrons: ratioChart, charge: chargeChart, photons: lightChart, decays: shareChart })[id]?.(c, box, theme, x, on, f);
  if (id === "moment") momentChart(c, box, theme, p.loops);
}

// --- in words -------------------------------------------------------------------------------------------------------------------
const FOUND = {
  s: (d, ins) => `${list(ins.map(nameOf))} meet and turn into ${article(d.carrier)} for a moment, and that becomes what comes out.`,
  t: (d) => `The two pass ${article(d.carrier)} from one to the other.`,
  u: (d) => `The two pass ${article(d.carrier)} from one to the other, with what comes out swapped over.`,
  contact: () => "All four lines meet at one point.",
  decay: (d) => (d.carrier ? `${article(d.carrier, true)} is made for a moment, far lighter than it should be. That is why this takes so long.` : "One vertex is all it takes."),
  tree: () => "One of the ways with three vertices.",
};
const article = (code, start = false) => {
  const word = code.startsWith("W") ? "a W" : { A: "a photon", Z: "a Z", g: "a gluon", H: "a Higgs" }[code] ?? `${/^[aeiou]/.test(NAMES[kindOf(code).id]) ? "an" : "a"} ${NAMES[kindOf(code).id]}`;
  return start ? `A${word.slice(1)}` : word;
};
const angles = (it) => (it.cut < 1 ? `, for $|\\cos \\theta|$ below ${it.cut}` : "");
const told = (it, on) => (it.width ? { value: total(it.width, on), text: (v) => (v ? `lasts ${lasting(HBAR / v)}` : "never happens") } : { value: total(it.sigma, on), text: amount });

function tellSandbox(f, p) {
  const { book } = f;
  const goal = goalOf(book?.id ?? p.goal);
  const how = "Drag vertices from the tray. Pull a loose end to where it should go, press a line to cut it, and drag a vertex back to the tray to be rid of it.";
  const key = `${how} The small chart adds up the arrows of those found.${book ? " Energy, angle and spins can be picked in the sandbox." : ""}`;
  if (!goal) return tellFree(f, how, p);
  const reaction = reactionOf(goal.ins, goal.outs);
  const n = reaction.diagrams.length;
  const on = reaction.diagrams.map((_, i) => f.found.includes(i));
  const have = f.found.length;
  const E = goal.E && !book ? p.total : goal.E;
  const it = worth(reaction, E);
  const whole = told(it, null);
  const now = told(it, on);
  const last = f.done?.index ?? null;
  const d = last === null ? null : reaction.diagrams[last];
  const alone = last === null ? null : told(it, on.map((_, i) => i === last));
  const name = written(goal.ins, goal.outs);
  const share = it.width || !whole.value ? null : now.value / whole.value;
  const miss = f.mine || have ? gauge(reaction, E ?? 1, on) : null;
  const force = goal.ins.concat(goal.outs).includes("A") ? "light" : "the strong force";
  let story;
  if (f.note) story = f.note;
  else if (d) story = `${FOUND[d.channel](d, goal.ins)}${n > 1 && alone.value < 1e-6 * whole.value ? " It counts for next to nothing here, because an electron is so light, but it belongs to the sum." : ""}`;
  else if (book && have === n) story = levelOf(book.id).won;
  else if (book && !have && !f.given.length && !f.showing) story = levelOf(book.id).ask;
  else if (!f.mine) story = `${name} can happen in ${n === 1 ? "one way" : `${n} ways`}, not counting loops, and the lab is drawing ${n === 1 ? "it" : "them"} for you. Each diagram stands for a number. Drag a vertex up from the tray to draw them yourself.`;
  else if (f.showing) story = "Watch where the vertices go. This one counts as shown, not as found.";
  else if (have + f.given.length === n) story = n === 1 ? `That is the only way. ${closing(p.goal)}` : `These are all ${n}. ${closing(p.goal)}`;
  else if (!have) story = `Find ${n === 1 ? "the one diagram" : `all ${n} diagrams`} of ${name}. The lines on the left come in, those on the right go out, and every vertex in between has to be one from the tray.`;
  else story = `${have} of ${n}. ${share !== null && share > 1.5 ? `So far they give ${three(share)} times too much. The amplitude of what is missing points the other way.` : "What else could carry it from left to right?"}`;
  const seen = f.numbers?.list.map((_, i) => !f.mine || on[i] || f.given.includes(i));
  return {
    story, key,
    figure: [`${have} of ${n}`, n === 1 ? `diagram of ${name}` : `diagrams of ${name}`],
    rows: [
      ...(f.numbers ? numberRows(f.numbers, f.codes, { on: seen, amount }) : []),
      [it.width ? "In nature, by all of them, it" : `Rate at ${energy(E)}, by all`, it.width ? whole.text(whole.value) : `${whole.text(whole.value)}${angles(it)}`],
      ["By those found", have && have < n ? now.text(now.value) : null],
      ["By this one alone", alone && n > 1 ? alone.text(alone.value) : null],
      ["Your best here", book && f.won ? `${"★".repeat(f.won.stars)}${"☆".repeat(3 - f.won.stars)} ${f.won.name}` : null],
      [`Symmetry of ${force}`, miss === null ? null : miss < 1e-6 ? "holds" : `broken by ${percent(miss)}`],
    ],
  };
}
const closing = (id) => ({
  top: "A top falls apart before it can even make a hadron.", muon: "With the Fermi constant and the muon's mass it gives the measured 2.197 µs to within half a percent.",
  muons: "Around 91 GeV the Z does nearly all the work, and far below it the photon.", compton: "Neither makes sense without the other: light by itself would then depend on how you choose to describe it.",
  photons: "Two photons are alike, so it takes both orders.", neutrino: "Only a neutrino of the electron's own kind has both of these.", higgs: "The first one does almost everything, and it is how a future collider would make Higgs bosons by the million.",
  pairs: "The neutrino's diagram alone gives over twice too much, and those of the photon and the Z take it back.", gluons: "Two of them would do for light. The third is there because gluons meet each other.",
  bhabha: "Forwards, the photon that passes between them wins by far.", bosons: "Leave out the Higgs and the rate rises with energy until it makes no sense. See that among the processes.", glue: "Nothing but gluons, and most of what happens when two protons meet.",
  creation: "Annihilation, turned round in time.", emu: "Compare the numbers of the three: at low energy only light counts.", drellyan: "Quarks do it as electrons do, but their charges are smaller, and their colours have to match.",
  moller: "The two electrons are alike, so each carrier comes twice, with a minus sign between.",
}[id] ?? "");
function tellFree(f, key, p) {
  const { is } = f;
  const magnet = is.magnet ? tellMagnet(is.magnet, p) : null;
  const outer = is.ins ? is.ins.length + is.outs.length : 0;
  const name = is.complete && is.ins.length && is.outs.length ? written(is.ins, is.outs) : null;
  const reaction = name && is.index !== null ? reactionOf(is.ins, is.outs) : null;
  const E = reaction && is.ins.length === 2 ? p.total : null;
  const low = E !== null && is.outs.length > 1 && E <= threshold(reaction);
  const it = reaction && !low && (is.ins.length === 1 ? is.outs.length <= 3 : is.outs.length === 2) ? worth(reaction, E) : null;
  const on = reaction?.diagrams.map((_, i) => i === is.index);
  const never = it?.width && !total(it.width);
  let story;
  if (f.note) story = f.note;
  else if (!f.mine) story = `Anything goes here, as long as every vertex is one from the tray. This is ${name}: a quark, its antiquark and a gluon, seen as three sprays of particles. That is how the gluon was found.`;
  else if (!is.vertices) story = "An empty board. Drag vertices up from the tray and pull their ends together.";
  else if (is.why === "pieces") story = `${is.pieces} pieces that do not hang together. Pull a loose end of one to the other.`;
  else if (is.why === "nothing") story = "Lines that point left come in, and lines that point right go out. This has only one of the two, so nothing can become of it by itself. Move a vertex to the other side.";
  else if (magnet) story = magnet.story;
  else if (is.why === "loop") story = `${is.loops === 1 ? "A loop." : `${is.loops} loops.`} What goes round can have any energy at all, and all of them count, so working it out means an integral. The lab does that for the electron as a magnet, with one loop and with two, and for a few more under Processes.`;
  else if (is.why === "many") story = "So many lines on the outside are fine as a diagram, but the lab works out no number for it.";
  else if (reaction && !it && endless(is)) story = `${name}, one of ${is.of} diagrams without loops. The softer the ${is.outs.includes("A") ? "light" : "gluon"} that goes out, the more often this happens, without end. Only loops put a bound to it, or a least energy that a detector can see, so the lab gives no rate.`;
  else if (low) story = `Every vertex is allowed, but there is not enough energy. It takes more than ${energy(threshold(reaction))}, and ${energy(E)} is set.`;
  else if (never) story = `Every vertex is allowed, but ${name} does not happen: there is not enough mass on the left to make what is on the right.`;
  else if (is.ins.length + is.outs.length === 3 && is.ins.length === 2) story = `Allowed, but energy and momentum cannot both be kept unless the energy is just right. Such a piece is part of a larger diagram.`;
  else story = `${name}, one of ${is.of === 1 ? "one diagram" : `${is.of} diagrams`} without loops. Press the end of a loose arrow to make it another particle.`;
  return {
    story, key,
    figure: magnet?.figure ?? [name ?? "–", name ? `${is.vertices} ${is.vertices === 1 ? "vertex" : "vertices"}, ${is.loops} ${is.loops === 1 ? "loop" : "loops"}` : "nothing to read yet"],
    rows: [
      ...(magnet?.rows ?? []),
      ...(f.numbers ? numberRows(f.numbers, f.codes, { on: f.numbers.list.map((_, i, { length }) => i === f.here || length <= SPREAD), here: f.numbers.list.length > 1 ? f.here : null, amount }) : []),
      ["Lines inside", is.vertices ? String(is.inner) : null], ["Lines outside", outer ? String(outer) : null],
      ["This diagram alone", it && !never ? (it.width ? `${unit(total(it.width, on), [[1, "GeV"], [1e-3, "MeV"], [1e-6, "keV"], [1e-9, "eV"]])}` : `${amount(total(it.sigma, on))} at ${energy(E)}`) : null],
      ["All of them together", it && !never && is.of > 1 ? (it.width ? unit(total(it.width), [[1, "GeV"], [1e-3, "MeV"], [1e-6, "keV"], [1e-9, "eV"]]) : `${amount(total(it.sigma))}${angles(it)}`) : null],
    ],
  };
}

function tellLevel(f, p) {
  const level = levelOf(p.level);
  const { state, ins, outs, name, rate, share, stars } = f;
  const target = nameOf(f.target);
  const key = level.span ? "Press what should go in, above the board, and drag vertices from the tray. Whatever is loose in the end comes out on the right: press such a line to make it another particle. The energy is the slider. The small chart keeps the rates that you have seen." : "Press what should fall apart, above the board, and drag vertices from the tray. Whatever is loose in the end comes out on the right: press such a line to make it another particle. The small chart keeps the rates that you have seen.";
  let story;
  if (f.note) story = f.note;
  else if (f.showing) story = "Watch where the vertices go. The stars are only for your own.";
  else if (state === "empty") story = level.ask;
  else if (state === "open") story = "What comes in on the left still has to meet something.";
  else if (state === "pieces") story = "These pieces do not hang together yet. Pull a loose end of one to the other.";
  else if (state === "loop") story = "Right at every vertex, but with a loop. Such a diagram is a small correction to simpler ones, so do without.";
  else if (state === "one") story = `So far only ${article(outs[0])}. ${ins.length === 2 ? "Energy and momentum cannot both be kept by one thing alone, so it has to become something else at once." : "It has to go on."}`;
  else if (state === "many") story = "This makes more than the lab can count here. Try it with fewer vertices.";
  else if (state === "soft") story = `${name} is right at every vertex, but it sends out ${outs.includes("A") ? "light" : "a gluon"}. The softer that is, the more often it happens, and only loops put a bound to it. Do without.`;
  else if (state === "other") story = `${name} is right at every vertex, but there ${level.twice ? "are not two Higgs bosons" : `is no ${target}`} in it.${outs.some((c) => kindOf(c).spin === 1 / 2) && FERMIONS.includes(level.make) ? " Press the end of a line to make it another particle." : ""}`;
  else if (!rate) story = level.span && f.E ? `Drawn right, but there is not enough energy. What comes out weighs ${energy(outs.reduce((s, c) => s + kindOf(c).mass, 0))} together.` : `Drawn right, but it does not happen: what comes out weighs more than what was there.`;
  else if (stars === 3) story = level.won;
  else if (level.span && f.E && stars < 3) story = `${name} works. ${level.from.length > 1 ? "Move the energy, and try what else could go in or come out." : "Now move the energy and look for more."}`;
  else story = `${name} works. ${stars === 2 ? "Something else does it sooner still." : "Something else does it far sooner."}`;
  const reaction = state === "made" && rate && f.index !== null ? reactionOf(ins, outs) : null;
  const it = reaction?.diagrams.length > 1 ? worth(reaction, f.E) : null;
  const mine = it ? total(it.width ?? it.sigma, reaction.diagrams.map((_, i) => i === f.index)) / total(it.width ?? it.sigma) : null;
  return {
    story, key,
    figure: [state === "made" ? f.read : "–", state === "made" ? `${name}${f.E ? ` at ${tuned(f.E, p)}` : ""}` : `Level ${f.level.index} of ${ALL.length}`],
    rows: [
      ["Of the best there is", state === "made" && rate ? percent(share) : null],
      ["Diagrams that share in it", it ? String(reaction.diagrams.length) : null],
      ["Yours by itself", mine === null ? null : percent(mine)],
      ["Your best here", f.won ? `${"★".repeat(f.won.stars)}${"☆".repeat(3 - f.won.stars)} ${f.won.name}` : null],
    ],
  };
}
const tuned = (E, { level }) => (level === "needle" ? `${E.toFixed(3)} GeV` : energy(E));

/** On the site, below the picture: keeps the stars in this browser from one visit to the next, and can clear them. */
function keeper(view, parent) {
  const slot = "qmkit-diagram-stars";
  let kept = {};
  try {
    for (const [id, it] of Object.entries(JSON.parse(localStorage.getItem(slot)) ?? {})) if (it && it.share > 0 && typeof it.name === "string") kept[id] = { stars: starsIn(id, it.share), share: it.share, name: it.name, E: it.E ?? null };
  } catch { /* nothing can be kept here, so stars last as long as the page */ }
  const save = () => {
    try {
      localStorage.setItem(slot, JSON.stringify(kept));
    } catch { /* as above */ }
  };
  const words = Object.assign(document.createElement("p"), { className: "key" });
  const clear = Object.assign(document.createElement("button"), { type: "button", textContent: "Clear the stars" });
  parent.append(words, clear);
  let clearing = false;
  const show = () => {
    const playing = view.params.view === "levels";
    const n = Object.values(kept).reduce((s, it) => s + it.stars, 0);
    words.textContent = n ? `${n} of ${3 * ALL.length} stars on this device.` : "Stars are kept on this device.";
    words.hidden = !playing;
    clear.hidden = !playing || !n;
  };
  clear.addEventListener("click", async () => {
    if (!confirm("Clear the stars on this device?")) return;
    [kept, clearing] = [{}, true]; // frames from before still have the old ones
    save();
    show();
    view.act("forget");
    await view.settled();
    clearing = false;
  });
  if (Object.keys(kept).length) view.act("recall", kept);
  view.on("frame", () => {
    const all = view.shown.frame.all ?? {};
    if (!clearing && Object.entries(all).some(([id, it]) => it.share > (kept[id]?.share ?? 0))) {
      kept = { ...kept, ...Object.fromEntries(Object.entries(all).filter(([id, it]) => it.share > (kept[id]?.share ?? 0))) };
      save();
    }
    show();
  });
  show();
}

const missing = (f) => list(f.names.filter((_, i) => !f.on[i]));
const STORIES = {
  muons(f) {
    const off = f.x - MZ;
    if (abs(off) < 4) return "Here the two together have just the mass of the Z, and its line is almost a real particle. Its diagram beats the photon's by hundreds to one. Watch its arrow swing round as you move the energy through the peak.";
    if (f.x < 55) return "Far below the Z, the photon does nearly all of it, and the rate falls as one over the energy squared. The Z's arrow is short and points the other way.";
    return off < 0 ? "On the way up to the Z. The two arrows still point apart, so each takes something from the other." : "Above the Z both arrows point the same way, and photon and Z count about alike. At such energies the two forces are one.";
  },
  bhabha: (f) => (abs(f.x - MZ) < 4 ? "At the Z's mass the Z shows here too, but electrons can also just pass a photon to each other. That goes mostly straight ahead, and colliders count it to know how many particles have met." : "Six ways, and the photon that is passed across beats all others, the more so the closer to straight ahead. Colliders count these to know how many particles have met."),
  compton: (f) => (f.x < 0.02 ? "Soft light is thrown back by an electron at the same rate whatever its colour: 0.665 barn, Thomson's number from before quantum theory." : f.x < 1 ? "The harder the light, the more of its energy the electron takes, and the less of it is scattered. That is Compton's effect of 1923." : "Hard light hardly notices the electron any more. What is left goes mostly forward."),
  pairs: (f) => "No two of these make sense without the third. Each by itself grows with energy without end, but the arrows of photon and Z point against the neutrino's, and together they fall. The rings are what OPAL measured at LEP. The curve lies up to a sixth above them, because light sent out by the beams is left out here.",
  bosons: (f) => "Two W and two Z meeting at one point, or a W passed across: these arrows are huge and almost cancel. What they leave still grows with energy, and the Higgs takes that away. Switch the Higgs off to see why people were sure that something had to turn up at the LHC.",
  hadrons: (f) => `Quarks cannot be seen, but they can be counted. Away from the Z each kind adds 3 times its charge squared, and the 3 is the number of colours. ${f.open.length === 3 ? "Here there is energy for u, d and s, so about 2." : f.open.length === 4 ? "Here c has joined them, so about 3⅓." : f.open.length === 5 ? (abs(f.x - MZ) < 8 ? "On the Z it is its couplings that count, and they make 20.7, as measured." : "Here there are five kinds, so about 3⅔ and a little for the gluons.") : "Now even the top takes part."}`,
  charge: (f, p) => `${f.x < 1e-3 ? "From far away the electron's charge is the one in the tables, 1/α = 137.04." : f.x < 0.3 ? "Closer in, the photon meets the cloud of electron pairs around a charge, and some of what hid it is left behind." : "Closer still, muons, taus and quarks turn up in the cloud as well. At the mass of the Z electricity is 6% stronger than from afar."} Empty space screens a charge the way water does.`,
  photons: (f) => "The Higgs has no charge, so it cannot meet light. It gets there by a loop of something that has both charge and mass. The W's arrow and the top's point against each other, and the W wins. In this way the Higgs was first seen in 2012.",
  decays: (f) => (abs(f.x - MH) < 3 ? "At the mass it has, a Higgs can fall apart in a remarkable number of ways. It likes heavy things best, but two W are too heavy, so one of them has to make do with less. The points are measured." : f.x > 162 ? "A Higgs this heavy would turn into two real W nearly every time. Nature did not choose this." : f.x < 122 ? "A lighter Higgs would mostly make b quarks." : "Two W, one of them too light, take over from b quarks well before there is mass enough for both."),
};
STORIES.moment = (_, p) => [
  "One diagram. In 1948 Schwinger found that it gives α/2π, which is right to one part in 700.", "Seven diagrams with two loops bring the gap down a hundredfold.", "72 with three loops. They were all worked out exactly by 1996.",
  "891 with four loops. From here on muons, hadrons and the weak force have to be counted as well.", "12,672 with five loops. Theory and measurement agree to about one part in ten billion. Hardly anything in science has been checked more closely.",
][p.loops - 1];

function tellProcess(f, p) {
  const { id, on } = f;
  const every = on.every(Boolean);
  const none = !on.some(Boolean);
  const cut = f.cut < 1 ? ", |cos θ| < 0.9" : "";
  const press = "Press a diagram to leave it out, and again to put it back.";
  if (REACTIONS[id]) {
    const big = f.alone.map((v, i) => [f.names[i], v]).sort((a, b) => b[1] - a[1]);
    return {
      story: none ? "With no diagram left, nothing happens." : every ? STORIES[id](f, p) : id === "bosons" && !on[0] && on.slice(1).every(Boolean) ? `Without the Higgs the rate goes on rising with energy. Somewhere above 1,000 GeV it would mean chances above 100%. So a world with W and Z needs a Higgs, or something else that does its work.` : `Without ${missing(f)} the rate would be ${f.part > 1.5 ? `${three(f.part)} times what it is` : f.part > 1.005 ? `${percent(f.part - 1)} higher` : f.part > 0.995 ? "the same to within half a percent" : `only ${percent(f.part)} of what it is`}. The other diagrams do not know that one is missing, but nature adds them all before it takes the square.`,
      figure: [amount(f.value), `${id === "compton" ? `for light of ${energy(f.x * 1e-3)}` : `at ${energy(f.x)}`}${cut}`],
      key: `${press} The arrows are for ${f.told}, at ${Math.round(p.angle)}°. Colour is their direction. The small chart has the rate against that angle.`,
      rows: [...big.slice(0, 4).map(([name, v]) => [`${capital(name)} alone`, amount(v)]), ["All together", every ? null : amount(f.whole)]],
    };
  }
  const story = STORIES[id](f, p);
  if (id === "hadrons") {
    if (f.R == null) {
      return {
        story: "With both the photon and the Z left out, there are no muon pairs to divide by, so R is not defined.",
        figure: ["none", "R needs a muon pair in the denominator"],
        key: "Turn the photon or the Z back on to count hadrons against muon pairs.",
        rows: [["Quarks that take part", f.open.join(", ")], ["All hadrons", amount(0)], ["Muon pairs", amount(0)]],
      };
    }
    return {
      story, figure: [three(f.R), `R at ${energy(f.x)}`], key: `${press} Steps are where a new kind of quark can first make a hadron. The sharp peaks that hadrons have there are left out.`,
      rows: [["Quarks that take part", f.open.join(", ")], ["The strong force adds", percent(f.more - 1)], ["All hadrons", amount(f.total)], ["Muon pairs", amount(f.muons)]],
    };
  }
  if (id === "charge") {
    const share = (v) => `${(100 * v).toPrecision(2)}%`;
    return {
      story, figure: [f.value.toFixed(2), `1/α at ${energy(f.x)}`], key: `${press} The ring is the value at the mass of the Z that experiments use. What quarks add is taken from measurements, because at low energy they are hadrons.`,
      rows: f.parts.map((v, i) => [`${capital(f.names[i])} add`, share(v)]),
    };
  }
  if (id === "moment") {
    return {
      story, figure: [f.value.toFixed(14), `a, with ${p.loops} ${p.loops === 1 ? "loop" : "loops"}`], key: "Press a card for so many loops. Under each is how many diagrams there are with that many. Only one of them is drawn.",
      rows: [["Measured in 2023", `${MEASURED[0].toFixed(14)}`], ["Theory is off by", `$${three(abs(f.gap) * 1e12)} \\times 10^{-12}$`], ["Diagrams so far", MOMENT.slice(0, p.loops).reduce((s, [, n]) => s + n, 0).toLocaleString("en-AU")]],
    };
  }
  if (id === "photons") {
    return {
      story, figure: [none ? "0" : unit(f.value, [[1e-3, "MeV"], [1e-6, "keV"], [1e-9, "eV"]]), `rate Γ for a Higgs of ${three(f.x)} GeV`], key: `${press} The kinks are where the Higgs is heavy enough to make two real W, or two real tops.`,
      rows: f.names.map((name, i) => [`${name} alone`, unit(f.alone[i], [[1e-3, "MeV"], [1e-6, "keV"], [1e-9, "eV"]])]),
    };
  }
  return {
    story, figure: [percent(f.shares[0]), "of its decays go to b quarks"], key: "Press a card to pick out its curve. Dashed: the mass that you set.",
    rows: f.names.map((name, i) => [name, percent(f.shares[i])]),
  };
}
function tellVertex(f, p) {
  const v = vertexOf(p.vertex);
  const asked = kindOf(p.matter);
  const matter = v.legs[0] === "in";
  const takes = !matter || f.line.some((c) => kindOf(c).id === p.matter);
  const it = strengthOf(v.id, f.line, strengths("weak"));
  const mass = ["WWH", "ZZH", "HHH"].includes(v.id);
  return {
    story: `${v.words}${takes ? "" : ` ${capital(asked.name)} is none of those${asked.kind === "neutrino" ? `, having no ${v.id === "ffA" ? "electric charge" : v.id === "ffg" ? "colour" : "mass"}` : ", having no colour"}, so the picture shows another.`}`,
    figure: [mass ? `${three(it)} GeV` : it < 1e-3 ? `$${(it * 1e6).toPrecision(2)} \\times 10^{-6}$` : three(it), "how strong it is"],
    key: "Press a vertex. An arrow that leaves counts as its antiparticle coming in, so everything in a column has to add up to 0.",
    rows: [["Can be made of", matter ? `${v.lines.length} choices of matter` : null]],
  };
}
function tellParticle(p) {
  const it = particle(p.particle);
  const mine = ofParticle(it.id).map(([id]) => vertexOf(id));
  const half = it.spin === 1 / 2;
  const sign = half && p.side === "anti" ? -1 : 1;
  const whole = (v) => (v ? signed(v, abs(v) === 1 ? 0 : 2, "+") : "0");
  return {
    story: half ? `${ABOUT[it.id]} ${handTold(p)}` : ABOUT[it.id],
    figure: [massOf(it.mass), `mass of the ${half ? calling(it.id, p.side, NAMES) : NAMES[it.id]}`],
    key: "Press a particle. Those with a bright edge are the ones it can meet at a vertex. Press a vertex to look at it more closely.",
    rows: [["Vertices with it", mine.map((v) => v.name).join(", ")], ["Charge", it.id === "W" ? "+1 or −1" : whole(sign * it.Q)], ["Lepton number", half ? whole(sign * it.L) : null], ["Baryon number", it.B ? `${sign > 0 ? "+" : "−"}⅓` : null]],
  };
}
/** What the hand means for the particle that is picked. */
function handTold({ particle: id, hand, side }) {
  const name = calling(id, side, NAMES);
  if (!exists(id, hand, side)) return `A ${hand}-handed ${name} has never been seen, and has no place here: no force would feel it.`;
  return chosenHand(hand, side) ? `As a ${hand}-handed ${name} the W feels it, as it does all in the table with a W beside them.` : `As a ${hand}-handed ${name} it has no weak charge, so the W passes it by. ${kindOf(id).colours === 3 ? "Light, the Z and the gluon" : "Light and the Z"} still feel it.`;
}
/** The mirror in words. */
function tellMirror(f, p) {
  const both = p.swap === "both";
  const triangle = `${(jarlskog() * 1e5).toFixed(1)} × 10⁻⁵`;
  const rest = both ? ["What the two still differ by, $J$", triangle] : ["", null];
  if (f.scene === "one") {
    const at = (rows, i) => rows.find(([id]) => id === "W")[i];
    const [here, there] = [at(f.here.rows, 2), at(f.image.rows, 2)];
    const name = calling(f.f, f.image.side, NAMES);
    const image = `${f.image.hand}-handed ${name}`;
    const slow = kindOf(f.f).mass > 0 && p.speed < 0.9;
    let story;
    if (!f.here.there && !f.image.there) story = `There is no ${f.here.hand}-handed ${calling(f.f, f.here.side, NAMES)}, and no ${image} either. Nothing stands on either side of the mirror.`;
    else if (!f.here.there) story = `There is no ${f.here.hand}-handed ${calling(f.f, f.here.side, NAMES)}. The mirror shows one that there is.`;
    else if (both) story = `This mirror turns left into right and matter into antimatter. A ${image} is felt by every force just as the ${f.here.hand}-handed ${calling(f.f, f.here.side, NAMES)} is, so nature does what it shows. Almost: the phase in the mixing of quarks tells the two apart by a hair.`;
    else if (!f.image.there) story = `In a mirror the spin turns over and the flight does not, so left becomes right. But a ${image} has never been seen. The world in the mirror is not one that there could be.`;
    else if (slow) story = "It flies slower than light, and a spin along or against its flight is then not quite the hand that the W goes by. At rest the W would meet both alike. Make it faster, and one of the two fades from the W's sight.";
    else story = `In a mirror the spin turns over and the flight does not, so left becomes right. Light${kindOf(f.f).colours === 3 ? " and the strong force do" : " does"} not mind. The Z does a little. The W ${there < here ? "hardly feels what the mirror shows" : "feels what the mirror shows, and hardly the thing itself"}: it goes for left-handed matter and right-handed antimatter.`;
    return {
      story, figure: [part(there), `of the ${image} is there for the W`],
      key: "The ring is the spin. Watch it turn the other way round in the mirror. The small chart has the same against the speed, dashed for the image.",
      rows: [[`Of the ${f.here.hand}-handed one here`, part(here)], ["The Z on the image, against here", f.here.rows.find(([id]) => id === "Z")[2] ? `${part(f.image.rows.find(([id]) => id === "Z")[2] / f.here.rows.find(([id]) => id === "Z")[2])}` : null], rest],
    };
  }
  const cobalt = f.scene === "cobalt";
  const a = f.here.lean;
  const [out, back] = [f.here, f.image].map(({ side }) => (side === "matter" ? "electrons" : "positrons"));
  const ways = a > 0 ? ["along", "against"] : ["against", "along"]; // where more go here, and where more go in the mirror
  const i = a > 0 ? 0 : 1;
  const matter = f.here.side === "matter";
  let story;
  if (abs(a) < 5e-3) {
    story = `${p.lined < 0.02 ? "The spins point every way, so no side is better than another" : cobalt ? `These ${out} are slow, and then the W does not mind which way they spin` : `With half of the most energy the ${out} go to both sides alike`}. The mirror shows nothing odd. ${p.lined < 0.02 ? "Line the spins up to see it." : cobalt ? "Make them faster." : "Give them more, or less."}`;
  } else if (both) {
    story = cobalt ? (matter ? "With anticobalt in the mirror, its positrons would go the way that the image shows. Nobody has enough of it to try, but antimuons do just this." : "Cobalt in the mirror sends its electrons the way that the image shows. That is how Wu and others saw it in 1957. Nobody has enough anticobalt to try what stands on the left.")
      : `${matter ? "An antimuon" : "A muon"} sends its ${back} the way that the image shows. So nature does not mind this mirror, or hardly: only quarks of all three kinds together give it away.`;
  } else if (cobalt) {
    story = `The nuclei are cold, and a magnet lines up their spins. More ${out} leave ${ways[0]} the spin than ${ways[1]} it. The mirror turns the spin over but not the way that they fly, so there more leave ${ways[1]} it. Nature never does that. ${matter ? "Wu and others saw it in 1957, months after Lee and Yang had asked whether anybody had ever looked." : "This is what the Standard Model says of anticobalt. Nobody has enough of it to try."}`;
  } else if (p.share < 0.5) story = `Slow ${out} lean the other way from fast ones, ${ways[0]} the spin. Still nature does not do what the mirror shows.`;
  else story = `${matter ? "A muon's" : "An antimuon's"} fast ${out} leave ${ways[0]} its spin, since both neutrinos go the other way and the W takes only ${matter ? "left-handed matter" : "right-handed antimatter"}. The mirror shows them leaving ${ways[1]} it, and that does not happen. Garwin, Lederman and Weinrich saw such a lean in 1957, days after Wu, with antimuons.`;
  return {
    story, figure: [part(f.here.rows[i][2]), `of the ${out} here leave ${ways[0]} the spin`],
    key: "The shape behind is how nature does it for a spin like that, longer where more go. The lines are what the mirror shows.",
    rows: [["The mirror shows", part(f.image.rows[i][1])], ["Nature, for the same spin", part(f.image.rows[i][2])], ["Lean, a in $1 + a \\cos \\theta$", signed(a, 2, "+")], [`Most energy of ${matter ? "an electron" : "a positron"}`, cobalt ? `${three(COBALT * 1e3)} keV` : "52.8 MeV"], rest],
  };
}
const ABOUT = {
  u: "Two of these and a d make a proton. The three together weigh one hundredth of it: the rest is the energy of gluons.", d: "Two of these and a u make a neutron. It is a little heavier than u, and so a neutron by itself falls apart and a proton does not.",
  c: "Found twice in the same month of 1974, as a very narrow peak in e⁻e⁺ and in protons on beryllium.", s: "Named for the particles it is in, which were made fast and fell apart strangely slowly. Only the weak force can change it.",
  t: "As heavy as an atom of ytterbium, and gone within 5 × 10⁻²⁵ s, before it can make a hadron. The Higgs meets nothing more strongly.", b: "It lives long enough to fly a few millimetres, and that is how detectors know it.",
  e: "The lightest thing with a charge, so it has nothing to fall apart into. All of chemistry is its doing.", m: "An electron in everything but its mass, 207 times larger. It lasts 2.2 µs, and one goes through your hand every second.", l: "The heaviest lepton, and the only one that can fall apart into hadrons.",
  ve: "It feels only the weak force. Some 60 billion from the Sun cross each square centimetre of you every second.", vm: "Born with a muon whenever a pion falls apart. In 1962 it turned out to be another kind than the electron's.", vt: "The last kind of matter to be seen, in 2000. All three neutrinos have a tiny mass in nature and none here.",
  g: "There are eight, and each has a colour and an anticolour. So they meet each other, and quarks never get away alone.", A: "Light. It has no charge, so two beams of it cross without noticing, but for tiny effects by way of loops.",
  Z: "A photon with mass, one could say. It meets neutrinos too, and counting how fast it falls apart showed in 1989 that there are three light kinds.", W: "The only one that turns one kind of particle into another. The Sun burns by it, and slowly, because it is so heavy.",
  H: "What is left to see of the field that gives the others their mass. Found in 2012, 48 years after it was thought of.",
};

const every = "1+2+3+4+5+6+7";
const has = (...ids) => ({ view, process: id }) => view === "processes" && ids.includes(id);
const during = (...ids) => ({ view, event }) => view === "nucleons" && ids.includes(event);
const before = (...ids) => ({ view, scene }) => view === "mirror" && ids.includes(scene);
const twoLoops = ({ view, loops }) => view === "loops" && loops === 2;
const slow = REACTIONS.compton.span;

/** What each outer line of the diagram can be set to, and what it is at the moment. */
function spinPlaces(p, frame) {
  const goal = goalOf(p.goal);
  const codes = frame?.codes ?? (goal ? [...goal.ins, ...goal.outs] : []);
  const first = frame?.of ?? goal?.ins.length;
  const now = frame?.numbers?.spins ?? spinsOf(p.spins, codes);
  return codes.map((code, i) => {
    const hands = handsOf(code);
    return [`${nameOf(code)} ${i < first ? "in" : "out"}`, hands, hands.find(([, words]) => now[i] !== null && words === spinWords(code, now[i]))?.[0] ?? hands[0][0]];
  });
}
/** The classics as something to try: the sandbox with all of their diagrams, at an energy where each is at its plainest. */
const TEXTBOOK = Object.fromEntries(CLASSICS.map(({ id, name }) => [name, { view: "sandbox", goal: id, total: { muons: 10, bhabha: 10 }[id] ?? goalOf(id).E ?? 200, spins: "auto" }]));
const DRAWN = ["sandbox", "levels"]; // the views with a board, whose sheet has the equation too
const beside = termsHand((p, state, view) => ({ nucleons: pressNucleons, loops: pressLoops, mirror: () => false }[state.params.view] ?? hand.down)(p, state, view), pointed);
export default define({
  name: "standard-model",
  title: "Standard Model Feynman diagrams",
  tab: "Feynman diagrams",
  line: "Draw Feynman diagrams by hand, and see what each one adds to the sum.",
  shape: "full",
  modes: "view",
  shelves: { Build: ["sandbox", "levels"], Explore: ["processes", "loops", "nucleons", "mirror"], Reference: ["vertices", "particles"] },
  compact: true,
  again: { label: "Restart", act: "restart" },
  thumb: { from: 0, to: 13.4, seconds: 10, fade: 0.5, width: 640 },
  params: {
    view: choice("View", [["sandbox", "Sandbox"], ["levels", "Levels"], ["processes", "Processes"], ["loops", "Loops"], ["nucleons", "Protons"], ["mirror", "Mirror"], ["vertices", "Vertices"], ["particles", "Particles"]], "sandbox", { brings: (id) => (id === "loops" ? { loops: 2 } : {}) }),
    goal: choice("Find all diagrams of", [...GOALS.map((g) => [g.id, written(g.ins, g.outs)]), ["free", "Anything you like"]], "muons", {
      when: (p) => p.view === "sandbox", brings: (id) => ({ total: goalOf(id)?.E ?? 200, angle: 60, spins: "auto" }), chapters: { "Textbook classics": CLASSICS.map((l) => l.id) },
    }),
    total: range("Energy of the two together", [0.001, 5000, 0.00001], MZ, {
      log: true, exact: true, unit: "GeV", text: energy, when: (p) => p.view === "sandbox" && goalOf(p.goal)?.ins.length !== 1, limits: ({ goal: id }) => [max(0.001, goalOf(id)?.ins.length > 1 ? 1.0001 * threshold(goalOf(id)) : 0), 5000],
    }),
    equation: choice("Equation and Lagrangian", [["on", "Show"], ["off", "Hide"]], "on", { look: true, advanced: true, note: "In the sandbox and the levels both, in the other views the Lagrangian alone. Without them the picture has all the room." }),
    level: choice("Level", ALL.map((l, i) => [l.id, `${i + 1}. ${l.name}`]), LEVELS[0].id, { when: (p) => p.view === "levels", chapters: { "Make something": LEVELS.map((l) => l.id), "Textbook classics": CLASSICS.map((l) => l.id) }, brings: (id) => ({ tune: levelOf(id).start ?? 40 }) }),
    tune: range("Energy of the two together", [0.001, 3000, 0.00001], LEVELS[0].start, {
      log: true, exact: true, unit: "GeV", text: tuned, when: (p) => p.view === "levels" && levelOf(p.level).span !== null, limits: ({ level }) => levelOf(level).span ?? [20, 300],
    }),
    process: choice("Process", PROCESSES.map(([id, name]) => [id, name]), "muons", {
      when: (p) => p.view === "processes", brings: (id) => ({ diagrams: every, angle: 60, energy: { muons: MZ, hadrons: 30, bhabha: MZ, pairs: 200, bosons: 1000 }[id] ?? MZ, higgs: MH }),
    }),
    energy: range("Energy of the two together", [2, 5000, 0.0001], MZ, {
      log: true, exact: true, unit: "GeV", text: energy, when: has("muons", "hadrons", "bhabha", "pairs", "bosons"), limits: ({ process: id }) => REACTIONS[id]?.span ?? [2, 400],
    }),
    light: range("Energy of the light", [slow[0], slow[1], 0.0001], 0.5, { log: true, text: (v) => energy(v * 1e-3), when: has("compton") }),
    angle: range((p) => ({ nucleons: "Angle at which it leaves", sandbox: "Angle of the first that comes out" }[p.view] ?? "Angle that the arrows are for"), [5, 175, 1], 60, { text: (v) => `${Math.round(v)}°`, when: (p) => p.view === "sandbox" || has(...Object.keys(REACTIONS))(p) || during("hit")(p) }),
    spins: letters("Spins along the flight", [["L", "against it"], ["0", "none along it"], ["R", "along it"]], "auto", { when: (p) => p.view === "sandbox", places: spinPlaces }),
    carries: range("Momentum that the photon carries", [0.0005, 1000, 0.0001], MZ, { log: true, text: energy, when: has("charge") }),
    loops: range("Loops", [1, 5, 1], 1, { whole: true, when: (p) => p.view === "loops" || has("moment")(p) }),
    gauge: range("Gauge $\\xi$, how light is written down", [-1, 4, 0.01], 1, { when: twoLoops, text: gaugeText }),
    soft: range("Mass lent to the photon", [1e-6, 1e-2, 1e-7], 1e-2, { log: true, advanced: true, when: twoLoops, text: softText, note: "Softer and softer photons make some of the diagrams infinite, each by itself. A tiny mass for the photon stops that, and it drops out of the sum." }),
    strength: range("How weak electricity is, $1/\\alpha$", [0.5, 200, 0.001], 137.036, { log: true, exact: true, when: (p) => p.view === "loops" && p.loops !== 2, text: (v) => String(+v.toPrecision(6)) }),
    higgs: range("Mass of the Higgs", [100, 200, 0.01], MH, { exact: true, unit: "GeV", text: (v) => `${three(v)} GeV`, when: has("photons", "decays") }),
    diagrams: several("Diagrams that count", [1, 2, 3, 4, 5, 6, 7].map((n) => [String(n), String(n)]), every, {
      advanced: true, when: (p) => twoLoops(p) || has("muons", "hadrons", "bhabha", "compton", "pairs", "bosons", "charge", "photons", "decays")(p), note: "In the order of the cards. Pressing a card does the same.",
    }),
    event: choice("What happens", EVENTS.map((e) => [...e]), "beta", { when: (p) => p.view === "nucleons", brings: (id) => ({ angle: id === "hit" ? 90 : 60 }) }),
    gap: range("How much heavier a neutron is", [0.2, 3, 0.001], GAP, { exact: true, unit: "MeV", text: (v) => `${three(v)} MeV`, when: during("beta") }),
    neutrino: range("Energy of the antineutrino", [1.5, 9, 0.01], 4, { text: (v) => `${three(v)} MeV`, when: during("catch") }),
    target: choice("What it meets", [["p", "A proton"], ["n", "A neutron"]], "p", { when: during("hit") }),
    beam: range("Energy of the electron", [0.02, 5, 0.001], 0.55, { log: true, text: energy, when: during("hit") }),
    struck: range("Quark that the photon goes to", [1, 3, 1], 1, { whole: true, look: true, when: during("hit"), advanced: true, note: "From the top. Pressing a quark does the same." }),
    carrier: range("Mass of what is passed across", [1, 1000, 0.01], PION, { log: true, exact: true, unit: "MeV", text: (v) => energy(v * 1e-3), when: during("pion") }),
    axial: range("How much the spins of the quarks count, g_A", [1, 1.667, 0.0001], AXIAL, { advanced: true, when: during("beta", "catch"), text: (v) => v.toFixed(3), note: "1 for a quark by itself, $5/3$ for three quarks at rest, and 1.275 as measured." }),
    vertex: choice("Vertex", VERTICES.map((v) => [v.id, v.name]), "ffW", { when: (p) => p.view === "vertices" }),
    scene: choice("What stands before the mirror", SCENES, "one", { when: (p) => p.view === "mirror", brings: (id) => ({ speed: id === "cobalt" ? 0.6 : 0.99, lined: id === "cobalt" ? 0.6 : 1, share: 0.9 }) }),
    matter: choice("Matter in it", FERMIONS.map((f) => [f, NAMES[f]]), "e", { when: (p) => (p.view === "vertices" && vertexOf(p.vertex).legs[0] === "in") || before("one")(p) }),
    particle: choice("Particle", PARTICLES.map((q) => [q.id, NAMES[q.id]]), "e", { when: (p) => p.view === "particles" }),
    hand: choice("Hand", [["left", "Left-handed"], ["right", "Right-handed"]], "left", { when: (p) => p.view === "particles" || before("one")(p), preview: handSwatch }),
    side: choice("Matter or antimatter", [["matter", "Matter"], ["anti", "Antimatter"]], "matter", { when: (p) => p.view === "particles" || p.view === "mirror" }),
    swap: choice("The mirror swaps", [["plain", "Left and right"], ["both", "Matter and antimatter too"]], "plain", { when: (p) => p.view === "mirror" }),
    speed: range((p) => (p.scene === "cobalt" ? "Speed of the electrons" : "How fast it flies"), [0, 0.999, 0.001], 0.99, {
      advanced: true, note: "Slower than light, a spin against the flight is not quite the half of the field that the W meets.", text: (v) => `${+(100 * v).toFixed(1)}% of light's`, when: (p) => before("cobalt")(p) || (before("one")(p) && kindOf(p.matter).mass > 0), limits: ({ scene }) => [0, scene === "cobalt" ? Math.floor(1e3 * COBALT_FASTEST) / 1e3 : 0.999],
    }),
    share: range("Energy of the electron, of the most it can have", [0.02, 1, 0.01], 0.9, { text: (v) => `${Math.round(100 * v)}%`, when: before("muon") }),
    lined: range("How well the spins line up", [0, 1, 0.01], 1, { text: (v) => `${Math.round(100 * v)}%`, when: before("cobalt", "muon") }),
    colours: choice("Colours", SCHEMES, "plain", { look: true, preview: swatch, when: (p) => p.view !== "mirror" }),
  },
  presets: {
    "The top of the Z": { view: "processes", process: "muons" },
    "Three that need each other": { view: "processes", process: "pairs", energy: 500 },
    "A world without the Higgs": { view: "processes", process: "bosons", energy: 2000, diagrams: "2+3+4+5+6+7" },
    "Best checked number": { view: "processes", process: "moment", loops: 5 },
    "Seven that add up": { view: "loops", loops: 2 },
    "12,672 diagrams": { view: "loops", loops: 5 },
    "Only gluons": { view: "sandbox", goal: "glue" },
    "Hit the needle": { view: "levels", level: "needle" },
    "A neutron falls apart": { view: "nucleons", event: "beta" },
    "Cobalt in a mirror": { view: "mirror", scene: "cobalt", side: "matter", swap: "plain", speed: 0.6, lined: 0.6 },
    "A slow electron has both hands": { view: "mirror", scene: "one", matter: "e", hand: "left", side: "matter", swap: "plain", speed: 0.3 },
    "A mirror that nature minds less": { view: "mirror", scene: "muon", side: "matter", swap: "both", lined: 1, share: 0.9 },
    "Draw anything": { view: "sandbox", goal: "free" },
    ...TEXTBOOK,
  },
  chapters: { "Textbook classics": Object.keys(TEXTBOOK) },
  buttons: [
    { label: "Show me", act: "show", when: (p) => p.view === "levels" || (p.view === "sandbox" && p.goal !== "free"), off: (f) => f.showing || (!f.level && f.mine && f.found.length + f.given.length >= f.slots), play: true },
    { label: "Undo", act: "back", when: (p) => p.view === "sandbox" || p.view === "levels", off: (f) => !f.back },
    { label: "Clear", act: "clear", when: (p) => p.view === "sandbox" || p.view === "levels", off: (f) => f.mine && !f.board?.vertices.length },
    { label: "Next level", when: (p) => p.view === "levels" && p.level !== ALL.at(-1).id, set: ({ level }) => ({ level: ALL[ALL.findIndex((l) => l.id === level) + 1].id }) },
    { label: "One loop more", when: (p) => p.view === "loops" && p.loops < 5, set: ({ loops }) => ({ loops: loops + 1 }) },
  ],
  clock: { unit: "seconds", step: 0.1, pace: () => 1 },
  still: (p) => (p.view === "sandbox" ? 3.4 : p.view === "loops" ? 12 : p.view === "mirror" ? 6 : 0),
  backends: ["js"],
  simulate: (p) => new Model(p),
  readings(f, p) {
    if (p.view === "levels" && !f.book) return { rate: f.rate, share: f.share, stars: f.stars, total: Object.values(f.all).reduce((s, w) => s + w.stars, 0) };
    if (p.view === "processes") return { x: f.x ?? p.loops, rate: f.value ?? f.R ?? f.shares?.[0], whole: f.whole ?? f.total ?? null };
    if (p.view === "loops") return { loops: f.loops, diagrams: f.up, sum: f.loops === 2 ? f.sum : f.terms[f.loops - 1] };
    if (p.view === "nucleons") return { value: f.life ?? f.area ?? f.rate ?? f.reach, reach: f.reach ?? null };
    if (p.view === "vertices") return { strength: strengthOf(p.vertex, f.line) };
    if (p.view === "mirror") return { here: f.here.rows.at(-1)[2], mirror: f.image.rows.at(-1)[1], nature: f.image.rows.at(-1)[2] };
    if (p.view === "particles") {
      const { mass, Q, T3, spin } = particle(p.particle);
      const sign = spin === 1 / 2 && p.side === "anti" ? -1 : 1;
      return { mass, charge: sign * Q || 0, weak: spin === 1 / 2 ? (chosenHand(p.hand, p.side) ? sign * T3 : 0) : T3 };
    }
    return { found: f.found.length, diagrams: f.slots || f.is.of, loops: f.is?.loops ?? 0, vertices: f.board.vertices.length, amplitudes: f.numbers?.list ?? null, sum: f.numbers?.sum ?? null, squared: f.numbers?.mean ?? null };
  },
  pictures: {
    stage: canvas(coloured((c, state) => {
      const { view } = state.params;
      const whole = { ...state, plot: (c, box, theme) => (view === "nucleons" ? nucleonChart : plot)(c, box, theme, state.frame, state.params) };
      if (DRAWN.includes(view)) draw(c, whole);
      else withTerms(c, whole, { nucleons, loops: loopsView, mirror }[view] ?? draw);
    }), {
      hint: null,
      label: "Feynman diagrams. In the sandbox, vertices from a tray are dragged onto a board, where their lines join to a diagram, and the diagrams found stand in a row at the top. Beside it stand the equation of the diagram and the Lagrangian, with the terms that it needs lit up, and in the other views the Lagrangian with the terms that count there. Other views show the diagrams of a process beside the arrows they add and a chart of the rate against energy, all diagrams of the electron's magnetism with one to five loops, protons and neutrons as three quark lines, something that spins beside its image in a mirror, all vertices of the Standard Model, and its seventeen particles.",
      hand: gentle({
        ...hand,
        down: (p, state, view) => (DRAWN.includes(state.params.view) ? hand : beside).down(p, state, view),
        over: (p, state) => (DRAWN.includes(state.params.view) ? hand : beside).over(p, state),
      }, { takes: (p, state) => !(DRAWN.includes(state.params.view) && holds(p, state)) }),
    }),
    chart: canvas(second, { label: "In the sandbox, what each kind of line stands for, and then the arrows of the diagrams found so far, end to end. For a process, the rate against the angle at which a particle leaves. For the mirror, how much of a particle the W meets at each speed, or how many electrons leave at each angle. For the vertices, what each kind of line stands for, and for the particles all masses on one axis." }),
  },
  words: [
    STORY,
    "A Feynman diagram is a term of a sum. Lines are particles, and each point where they meet is a vertex, one of the few things that the Standard Model lets happen. Every diagram stands for a complex number, its amplitude, drawn here as an arrow. Nature adds the arrows of all diagrams with the same lines outside, and the square of what comes out is the rate.",
    "The lab works these numbers out from the diagrams themselves, with nothing about any reaction put in beforehand.",
  ],
  tools: (view, parent) => {
    keeper(view, parent);
    calculators(view, parent);
  },
  tell: (f, p) => ({ sandbox: tellSandbox, levels: f.book ? tellSandbox : tellLevel, processes: tellProcess, nucleons: tellNucleon, loops: tellLoops, mirror: tellMirror, vertices: tellVertex, particles: (_, q) => tellParticle(q) })[p.view](f, p),
  notes: [
    ["How a diagram becomes a number", `Each line that comes in or goes out brings a spinor or a polarisation, each vertex its rule, and each line inside a propagator. The lab multiplies them out as matrices for every combination of helicities, adds the diagrams, squares, and sums over angles. It finds the diagrams by itself too, by joining lines with vertices in every way there is. Masses are kept, and W and Z are in unitary gauge, where every line is a particle that exists.`],
    ["One amplitude as a number", "In the sandbox you pick the energy, the angle and the spins, and the lab says what each diagram gives. The angle is that of the first that comes out, about the common middle, or for a decay from the axis of the spin. More than two that come out share the momentum evenly. Spins are told along each particle's own flight. The phase that all diagrams have in common means nothing, so they are turned together until the first is real. What each diagram gives, the angle between two of them and with it their interference can depend on how light, W and Z are written down, here in unitary gauge. Only the sum is the same in every way of writing them, so only the sum can be measured. Interference is how much its square is above or below the sum of the squares. If the two that come out are alike, $d\\sigma/d\\Omega$ counts either of them. With quarks or gluons outside, the numbers are for one choice of colours, which is told, and $|\\mathcal{M}|^2$ over all spins has all of them."],
    ["The equation beside the diagram", "It is written as you draw. An outer line gives a spinor or a polarisation, a vertex its rule, a line inside a propagator, and matter is written against its arrow. A loose end has no factor yet, so its index stays open. Two diagrams in which two alike have changed places differ in sign, and that stands in front. A loop is an integral over its momentum: the lab writes it with its signs and with how often it counts, $1/2$ for two gluons that can change places, but does not work it out from there. This equation is of the one diagram on the board, and the rate needs the sum of all of them. Tests read these equations sign by sign, and all come to the lab's numbers to 13 digits."],
    ["The Lagrangian", "All 25 terms of it, once the Higgs field has settled: six say how each kind of particle travels, and nineteen what may meet what. Those that the diagram needs are bright, those that you have used before are paler. It stands in every view: point at a term to see what has it, and press one to see its vertex. All 12,672 diagrams with five loops come from three of the terms. $i$ times a term, with a wave put in for each field, is the rule of its vertex. A W, Z or $F$ with two indices is made of slopes, as the electric and magnetic field are of A. For light and gluons the last part of the first term is a choice of gauge, and no rate depends on it. Neutrinos have no mass here, and the ghosts that gluon loops need are left out, as are terms that only count in empty space."],
    ["The colours", "Lines, vertices and what belongs to them in the equation and the Lagrangian can have a colour: one for each kind of particle, for the force that acts, for the size of the electric charge, or for the generation. The key is at the bottom of the picture. Where a scheme says nothing about something, it stays as it was, like matter by force, or a vertex by particle. At a vertex with a Higgs line the Higgs counts as what acts, and W, photon and Z together count as the weak force. These colours are no phases. Only the arrows that add up have a colour that means one, with every scheme."],
    ["Why all diagrams are needed", "Light and gluons can be described in more than one way, and what happens must not depend on it. In the sandbox the lab tries that: it puts the momentum of a photon or gluon in place of its polarisation. All diagrams together then give 0. Some of them alone do not, so what they give means nothing by itself. Diagrams with W bosons hang together in the same way, and there it shows as a rate that grows without end."],
    ["What may meet what", "The tray has every vertex of the Standard Model, nineteen if one counts by kind. Lines join if they are the same particle, with the arrows of matter in line. Nothing else needs checking, because every vertex by itself keeps electric charge, colour, and the numbers of quarks and of leptons. In the sandbox quarks mix as they do in nature, so a W can turn u into d, s or b."],
    ["The levels", "A level asks for a particle, and every line that is loose in the end comes out on the right. The rate is that of the whole reaction, with all diagrams that have the same lines outside, because nature adds them all. Yours by itself is told beside it. A share of 30% of the best rate there is gives the second star, and 90% the third. The best was found by trying everything that a level allows, over its whole range of energies. Where something can go straight on, only angles with $|\\cos \\theta|$ below 0.9 count. A decay is told as the time within which it would happen once if there were no other. Levels 11 to 20 are reactions out of the textbooks. There the stars are for the diagrams that you find yourself: one for the first, two for half of them and three for all."],
    ["Loops", "A diagram with a loop has a momentum in it that nothing fixes, and all its values count. Each loop makes a diagram smaller by a factor of about $\\alpha/\\pi$, or $\\alpha_s/\\pi$ for gluons. The sandbox says when there is a loop. For an electron, a muon or a tau and one photon it also knows which diagram of its magnetism that is, and with one loop or two what it gives: pick Anything you like and draw one. Four processes have loops: there the lab uses the known results, and says from whom they are. The view called Loops goes further with one of them."],
    ["Two loops, one by one", "The lab has a formula for each of the seven, worked out from the rules by its own tests, for any gauge. The gauge says how light is written down: $\\xi = 1$ is Feynman's, 0 Landau's. Mass and charge are taken as measured, and what the loops would change of them is taken off where it arises. Four of the seven are infinite by themselves, because of ever softer photons, so the photon is lent a tiny mass. Gauge and mass drop out of the sum, and only the sum was ever measured."],
    ["All the diagrams", "The lab pairs the ends of the photons in every way, leaves out what falls in two when one line is cut, and keeps each diagram once. Closed electron loops with an odd number of photons are left out, because going round the other way they cancel. That gives 1, 7, 72, 891 and 12,672, the numbers in the literature. Beyond five loops they are only counted (Cvitanović, Lautrup and Pearson, Physical Review D 18, 1939, 1978)."],
    ["Why the sum has to stop somewhere", "From $n$ loops to one more, the number of diagrams grows by a factor of about 2n. A factor $\\alpha/\\pi$ for a loop cannot make up for that for ever. If all diagrams counted alike, the terms would grow again from about 214 loops on. In truth they cancel each other for the most part, so where it happens is not known. Freeman Dyson argued in 1952 that it must happen. Long before that, the sum is as good as anyone could wish."],
    ["Numbers that go in", `Measured values are from the Particle Data Group, 2026: $1/\\alpha = 137.036$, $G_F = 1.16638 \\times 10^{-5}\\,\\mathrm{GeV}^{-2}$, $\\alpha_s = 0.118$ and the masses ${MW} GeV for W, ${MZ} for Z and ${MH} for the Higgs. Where W, Z or Higgs bosons come in or go out, all strengths follow from G_F and the masses, with $\\sin^2\\theta = 1 - m_W^2/m_Z^2 = 0.223$, because the diagrams cancel only if they fit exactly. For matter that meets through a photon or a Z the lab takes the measured $\\sin^2\\theta = 0.2315$ and the charge that runs. For light on electrons it takes the charge at rest.`],
    ["Protons and neutrons", "Each is drawn as three lines, one for each of its quarks, and a bracket says that they belong together. In truth there is a crowd of gluons and of pairs that come and go between them; the few pale coils only stand for that. No diagram gives how it all holds together, so what it does to a number is measured: how much the spins count $(g_A)$, how strong a magnet each is, and how the charge is spread. The rest is worked out from the W and the photon as everywhere in this lab."],
    ["A neutron's life", `The rate is $G_F^2|V_{ud}|^2(1 + 3g_A^2)$ times the room that electron and neutrino have, with the pull of the proton on the electron and 3.9% for light that is sent out and taken back (Czarnecki, Marciano and Sirlin, Physical Review D 100, 073008, 2019). It comes to ${Math.round(1 / betaRate())} s, against ${LIFE[0]} ± ${LIFE[1]} s as measured. Where the slider makes the neutron heavier or lighter, g_A and the rest stay as they are. The antineutrino that a proton catches has the same strengths, with the recoil to first order (Vogel and Beacom, Physical Review D 60, 053003, 1999). A reactor is taken as uranium-235 alone (Huber and Schwetz, Physical Review D 70, 053011, 2004).`],
    ["What an electron sees in a proton", "The curves are Rosenbluth's formula. How much of the charge and of the magnet answers falls as $(1 + Q^2/0.71\\,\\mathrm{GeV}^2)^{-2}$, as Hofstadter found, which is good to some percent up to a few GeV. The charge inside a neutron follows Galster's fit. The three small arrows are the charges of the quarks, which add up like this only for a photon that is too coarse to tell them apart."],
    ["Two of them hold on", "Yukawa's thought of 1935: what is passed across lives on borrowed energy $mc^2$, and gets no further than about $\\hbar/mc$. The pull then falls as $\\exp(-r/\\lambda)$ on top of what light would do, and only that factor is drawn. The pion is the lightest thing that can cross, so it reaches furthest. The part of the pull that holds most of a nucleus together is shorter, and takes two pions or heavier things."],
    ["What was checked", "The amplitudes were held against the formulas in textbooks for muon pairs, Compton scattering, Bhabha scattering, a quark pair into two gluons and gluons on gluons, and agree to many digits. The Z peak is 1,983 pb, as its measured widths say. The muon lasts 2.19 µs, measured 2.197. A Z falls apart into e⁻e⁺ at a rate of 83.4 MeV, measured 84.0. With all diagrams, W pairs fall with energy, and photon or gluon by gluon the symmetry holds to 15 digits. MadGraph, a program that others use for this, has the same $|\\mathcal{M}|^2$ in 47 reactions for every choice of spins, and FeynCalc has it as a formula in 13. Under the settings of the sandbox the lab writes a file for either."],
    ["W pairs and the measurement", "The points are those of OPAL, one of the four experiments at LEP (European Physical Journal C 52, 767, 2007). The lab's curve is above them by 10 to 25%, more so near the start. That is mostly light sent out by the electrons before they meet, which takes away energy, and at the very start the W's short life, which lets a pair be made slightly early. Calculations with both agree with the points."],
    ["W bosons into Z", "The bosons here swing along their flight. Such a W or Z is what became of a part of the Higgs field, so their scattering asks what gives them mass. The small chart has one Z in every direction, so each event is in it twice, once for each Z, while the rate counts it once. The diagram with four lines and those with a W grow as the fourth power of the energy, and cancel. What is left grows as the square, and the Higgs cancels it. Lee, Quigg and Thacker showed in 1977 that without a Higgs below about 1,000 GeV the theory would break down."],
    ["The charge that runs", "Loops of electrons, muons and taus are worked out at one loop. What quarks add is taken from measured rates of e⁻e⁺ into hadrons (Burkhardt and Pietrzyk, Physical Review D 84, 037502, 2011), each stretch of energy put at one place, which is good to some 5% of it at 1 GeV and better above. The curve is for a photon that is passed across, whose momentum squared is negative. At the mass of the Z the sum is $1/\\alpha = 128.96$."],
    ["The electron as a magnet", "a is by how much the electron's magnetism exceeds what Dirac's equation says. The numbers for each loop are those of Schwinger, Petermann and Sommerfield, Laporta and Remiddi, and Laporta. The fifth is Volkov's of 2024: an older value was 14% too large, and its authors have since corrected it. The measurement is by Fan and others (Physical Review Letters 130, 071801, 2023). The value of α used here leans partly on that same measurement. Measured with rubidium and with caesium atoms instead, which disagree slightly with each other, α gives agreement to about one part in a billion."],
    ["Hadrons", "$R$ is worked out with massless quarks, each from the energy where the lightest hadrons with it can be made, and with what gluons add up to third order in $\\alpha_s$. Real data have towers of narrow peaks just below each step, at the ψ and the Υ, which this leaves out."],
    ["What a Higgs becomes", "Rates to matter use quark masses that run up to the Higgs' mass, with the strong force to third order. Those to W and Z let both be off their mass. Gluons and light come by way of loops. All shares agree with the tables of the LHC Higgs working group to 3% of their value. Z with a photon, 0.15%, and muons, 0.02%, are left out. Points are measured shares."],
    ["Where it stops being right", "Every number in the sandbox is of the lowest order, so it is off by some percent, and for gluons by half or more. Light sent out by the beams is left out, which at the top of the Z takes away about a quarter. Quarks and gluons come out as if they were free, but a detector sees sprays of hadrons. Neutrinos have no mass here. The phase in the mixing of quarks is there, but at the lowest order nothing here shows how it tells matter from antimatter."],
    ["Left, right and the mirror", `A mirror turns over whatever goes round but leaves alone what flies past it, so a particle that spins against its flight has an image that spins along it. In the mirror "left-handed" is that spin against the flight, its helicity, which is what a detector sees. In the table of particles it is the half of the field that a force meets, its chirality. Without mass they are the same. With mass a left-handed electron of speed $v$ has $(1 + v/c)/2$ of itself in the left half, and a right-handed one $(1 - v/c)/2$. The bars are the squares of the strengths, each against the half that the force likes better. Cobalt's electrons leave as $1 - P (v/c) \\cos \\theta$, with $P$ for how well the nuclei are lined up. Wu and others (Physical Review 105, 1413, 1957) had about 60% for both, and found at least 70% of the greatest lean there can be, where the Standard Model says all of it. A muon's leave as $3 - 2x - P (2x - 1) \\cos \\theta$, with $x$ for the share of the energy. With both swaps the mirror is right for everything that this lab can show. What is left over comes with $J = ${(jarlskog() * 1e5).toFixed(1)} \\times 10^{-5}$ from the phase in the mixing of quarks. It was first seen in kaons in 1964.`],
    ["Where to read more", "Peskin and Schroeder, An Introduction to Quantum Field Theory, has all of the rules and most of the reactions. The signs here differ from theirs in one place: the electron's charge is $-e$ with $e$ above 0. Djouadi, Physics Reports 457, 1 (2008), has the decays of the Higgs."],
  ],
});
