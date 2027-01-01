// Close the interferometer: a cloud of helium falls, pulses of light split it and turn its halves around, and it interferes with itself
// only if they are brought back to one place at one speed. The player puts the pulses in. demos/parts/ladder.js flies the cloud.

import { Ladder, RUNGS, add, halves, momentum } from "./parts/ladder.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, disc, percent, pixels, polyline, signed } from "./kit/draw.js";
import { inTurn } from "./kit/effects.js";
import { canvas } from "./kit/pictures.js";
import { HUES, hues, level as shade } from "./kit/plain.js";

const { PI, SQRT2, abs, atan2, floor, hypot, max, min, round, sin, sqrt } = Math;
const TAU = 2 * PI;
export const BENCH = { from: 0, to: 3200, first: 300, last: 2700, columns: 320, apart: 3, pace: 0.4, part: 50 }; // µs; `apart` in durations, `part` in µm
const MOST = 330; // µm that the picture ever shows to either side
const TICKS = 18; // that are heard in a turn of the phase
const STIFF = 20; // µm that a pulse is dragged up or down before it lets go of its pair
const LOOKS = 48; // phases that a fringe is worked out at

const split = (t, pair = 0) => ({ kind: "splitter", t, pair });
const mirror = (t, pair = 0) => ({ kind: "mirror", t, pair });
const fixed = (it) => ({ ...it, fixed: true });
const OPEN = [fixed(split(BENCH.first))];
const ENDS = [...OPEN, fixed(split(BENCH.last))];
const wide = { window: 900, points: 1024, fine: 4 };
/**
 * The levels. `given` are pulses that stay where they are, `left` how many the player has, `spread` the cloud's in mm/s, `goal` the fringe
 * that is wanted, `dark` when there is no light, `least` and `most` limits for the phase that gravity writes, in rad, `pairs` for atoms that
 * come in twos out of a collision, and `rungs` where a pulse can be aimed at one cloud. `answer` is one way to do it. The halves
 * always have to get BENCH.part µm apart on the way: two splitters side by side are one long pulse, whose fringe needs no loop.
 */
export const LEVELS = [
  {
    name: "First loop", hint: "Place a mirror, then a beam splitter where the halves meet", given: OPEN, left: { mirror: 1, splitter: 1 }, spread: 2, goal: 0.9,
    words: "The first pulse has split the cloud in two. Send the halves back with a mirror, then bring them together on a second beam splitter.",
    done: "The halves spent as long apart as they did coming back.", answer: { duration: 10, pulses: [mirror(1400), split(2500)] },
  },
  {
    name: "No mirrors", hint: "Two beam splitters and no mirror", given: OPEN, left: { mirror: 0, splitter: 2 }, spread: 2, goal: 0.45,
    words: "Only beam splitters are left. They turn half of each cloud around, and that half can still meet.",
    done: "Half of the atoms take ways that never meet, so half is the most there is to get.", answer: { duration: 10, pulses: [split(1400), split(2500)] },
  },
  {
    name: "Lights out", hint: "Two mirrors, one on each side of the dark", given: ENDS, left: { mirror: 2, splitter: 0 }, spread: 2, goal: 0.85, dark: [1150, 1850],
    words: "The laser is off just when one mirror would have to come. Two mirrors can do it.",
    done: "The clouds crossed on the way, and the time spent on either side came out the same.", answer: { duration: 10, pulses: [mirror(700), mirror(1900)] },
  },
  {
    name: "Blind to gravity", hint: "Close it, then slide both mirrors until gravity cancels", given: ENDS, left: { mirror: 2, splitter: 0 }, spread: 2, goal: 0.85, most: 5,
    words: "Falling writes a phase between the halves. Close the loop so that gravity adds up to less than 5 rad.",
    done: "A figure of eight: what falling writes in the first half, the second takes back.", answer: { duration: 10, pulses: [mirror(900), mirror(2100)] },
  },
  {
    name: "Warm cloud", hint: "The duration of the pulses is set under the picture", given: OPEN, left: { mirror: 1, splitter: 1 }, spread: 8, goal: 0.88,
    words: "This cloud holds four times the spread of velocities, and a long pulse turns only some of them. Change the duration of the pulses too.",
    done: "Short enough for the whole cloud, and long enough to leave the other momentum states alone.", answer: { duration: 7, pulses: [mirror(1400), split(2500)] },
  },
  {
    name: "Two halves", hint: "What do two half turns make?", given: OPEN, left: { mirror: 0, splitter: 3 }, spread: 2, goal: 0.9,
    words: "No mirror again, and this time nearly every atom has to come back. What do two half turns make?",
    done: "Two beam splitters in quick succession turn every atom over, as one mirror would.", answer: { duration: 7, pulses: [split(1389), split(1411), split(2500)] },
  },
  {
    name: "Wider apart", hint: "Press beside a cloud, on the side to kick it to", given: OPEN, left: { mirror: 5, splitter: 1 }, spread: 2, goal: 0.8, least: 200, rungs: true, ...wide,
    words: "Let gravity write at least 200 rad. One kick each way gives 116 at most, so kick one cloud again: a pulse turns only the clouds with the momentum it is made for. Press beside a cloud, on the side that it should be kicked to.",
    done: "Twice as far apart for most of the way, and so twice the phase.",
    answer: { duration: 10, pulses: [mirror(400, 1), mirror(1400, 1), mirror(1500), mirror(1600, 1), mirror(2600, 1), split(2700)] },
  },
  {
    name: "Pairs", hint: "Close the loop for both atoms at once", given: [], left: { mirror: 1, splitter: 1 }, spread: 4, goal: 2.5, pairs: true,
    words: "Two atoms fly out of a collision, one up and one down, in both ways at once. The pulses act on both. Either atom alone shows no fringe. Together they can: get S to 2.5.",
    done: "No account in which each atom carries its own answers gets past 2.", answer: { duration: 7, pulses: [mirror(1400), split(2500)] },
  },
  {
    name: "Free bench", hint: "Any pulses, anywhere", given: [], left: { mirror: Infinity, splitter: Infinity }, spread: null, rungs: true, ...wide,
    words: "Any pulses, anywhere, on any of the clouds.", start: [split(300), mirror(1400), split(2500)],
    answer: { duration: 10, pulses: [split(300), split(1100), split(1700), split(2500)] },
  },
];
const levelOf = ({ level }) => LEVELS[level - 1];
const byTime = (a, b) => a.t - b.t;
const phases = Array.from({ length: LOOKS + 1 }, (_, i) => (TAU * i) / LOOKS);
const at = (r) => r - RUNGS.low;

// --- the simulation ----------------------------------------------------------------------------------------------------------------
/** Ladders are costly to set up, so one is kept for each cloud and duration, up to a few. */
const ladders = new Map();
function ladderFor(level, duration, spread) {
  const { window = 460, points = 512, fine = 1 } = level;
  const key = [duration, spread, window].join();
  const it = ladders.get(key) ?? new Ladder({ duration, spread, window, points, fine });
  ladders.delete(key);
  ladders.set(key, it);
  if (ladders.size > 6) ladders.delete(ladders.keys().next().value);
  return it;
}

/**
 * CHSH from four settings: the correlation for each phase of one atom's light, with that of the other's at 0 and a quarter turn on. The first
 * atom's two settings are a quarter turn apart too, wherever they do best. A pair of which an atom went elsewhere counts 0 and is not left
 * out, so the bound of 2 for accounts in which each atom carries its own answers needs no fair sampling.
 */
export function chsh(one, two) {
  let best = 0;
  for (let i = 0; i < LOOKS; i++) {
    const j = (i + LOOKS / 4) % LOOKS;
    const E = [one[i], one[j], two[i], two[j]];
    const all = E.reduce((a, b) => a + b, 0);
    for (const v of E) best = max(best, abs(all - 2 * v));
  }
  return best;
}
const SPREAD = Array.from({ length: 13 }, (_, i) => 0.6 * (i - 6)); // errors of a phase, against their rms
/** What a function of the phase gives on average where the phase is out at random, by `noise` rad rms. */
export function averaged(f, noise) {
  if (!noise) return f;
  const weights = SPREAD.map((z) => Math.exp(-(z * z) / 2));
  const all = weights.reduce((a, b) => a + b);
  return (phase) => SPREAD.map((z) => f(phase + noise * z)).reduce((sum, row, k) => row.map((v, i) => (sum[i] ?? 0) + (weights[k] / all) * v), []);
}
/** Everything about one arrangement of pulses that does not depend on the phase of the last. `noise` is how far that is out, rms, in rad. */
export function arrange(ladder, pulses, { pairs = false, noise = 0 } = {}) {
  const birth = pulses.length && !pairs ? pulses[0].t : BENCH.first; // where x = 0
  const starts = pairs ? [0, 1] : [0];
  const clouds = starts.map((r) => ladder.start(r, { at: birth, smallest: pairs ? birth : 0 }));
  const last = pulses.at(-1) ?? null;
  // Sources: what is flown, each with how much of it there is.
  let sources = [[1, clouds[0]]];
  let outputs, turned;
  if (pairs) {
    // One atom was found going up. That leaves the other in a mixture of the two ways, which is taken apart into two pure clouds.
    const other = (phase) => {
      const ends = clouds.map((it) => ladder.fly(it, pulses, phase).at(-1));
      return [0, 1].map((r) => partner(ends, r));
    };
    const partner = (ends, r) => {
      const [i, j] = [at(r), at(r)];
      const cross = ladder.overlap(ends[0], i, ends[1], j);
      return halves(ladder.overlap(ends[0], i, ends[0], j)[0] / 2, ladder.overlap(ends[1], i, ends[1], j)[0] / 2, cross.map((v) => v / 2))
        .filter(([worth]) => worth > 1e-9).map(([worth, up, down]) => [worth, add(up, clouds[1], down, clouds[0])]);
    };
    const scan = (both) => both.map((list) => list.map(([worth, it]) => [worth, last ? averaged(ladder.fringe(ladder.fly(it, pulses).at(-2), last), Math.SQRT2 * noise) : () => ladder.shares(it)])); // each atom has its own light, and only their sum counts
    const both = other(0);
    sources = both[1];
    outputs = scan(both);
    turned = scan(other(PI / 2)); // and with the other atom's light a quarter turn on
  } else outputs = [[[1, last ? averaged(ladder.fringe(ladder.fly(clouds[0], pulses).at(-2), last), noise) : () => ladder.shares(clouds[0])]]];
  const sum = (list, phase) => list.reduce((all, [worth, f]) => f(phase).map((v, i) => worth * v + (all[i] ?? 0)), []);
  const all = sources.reduce((s, [worth]) => s + worth, 0);
  const shares = (phase) => sum(outputs.at(-1), phase).map((v) => v / all);

  // The fringe: how far the phase moves the best output, as a share of all atoms.
  const swing = (values) => [Math.min(...values), Math.max(...values)];
  let [height, contrast, lines, S] = [0, 0, [], null];
  if (pairs) {
    const joint = (parts) => phases.map((f) => {
      const [down, up] = parts.map((list) => sum(list, f));
      const same = up[at(1)] + down[at(0)];
      return [same, up[at(0)] + down[at(1)]];
    });
    const table = joint(outputs);
    const E = table.map(([same, other]) => (same - other) / max(same + other, 1e-12));
    const [low, high] = swing(E);
    height = contrast = (high - low) / 2;
    S = chsh(...[table, joint(turned)].map((rows) => rows.map(([same, other]) => same - other)));
    lines = [["Both the same way", table.map(([v]) => v)], ["Opposite ways", table.map(([, v]) => v)]];
  } else {
    const table = phases.map(shares);
    const each = table[0].map((_, i) => swing(table.map((row) => row[i])));
    const best = each.reduce((m, [low, high], i) => (high - low > each[m][1] - each[m][0] ? i : m), 0);
    height = each[best][1] - each[best][0];
    contrast = height / max(each[best][0] + each[best][1], 1e-12);
    lines = each.map(([, high], i) => [i, high]).filter(([, high]) => high > 0.05).sort((a, b) => b[1] - a[1]).slice(0, 3)
      .map(([i]) => [output(i + RUNGS.low), table.map((row) => row[i])]);
  }

  // The two ways that the last pulse is to join, and how far apart they are when it comes.
  const before = pulses.slice(0, -1);
  const ways = ladder.ways(starts, pulses);
  let join = null;
  if (last) {
    const early = ladder.ways(starts, before);
    for (const a of early) {
      if (a.rungs.at(-1) !== last.pair) continue;
      for (const b of early) {
        if (b.rungs.at(-1) !== last.pair + 1 || (pairs && a.rungs[0] === b.rungs[0])) continue;
        const gap = ladder.where(b, before, birth, last.t) - ladder.where(a, before, birth, last.t);
        const worth = sqrt(a.weight * b.weight) * (1 + 1 / (1 + abs(gap) / 10));
        if (!join || worth > join.worth) join = { worth, gap, widest: ladder.widest(a, b, before, birth), fall: ladder.fall({ rungs: [...a.rungs, last.pair] }, { rungs: [...b.rungs, last.pair] }, pulses) };
      }
    }
  }
  return { ladder, pulses, pairs, birth, sources: sources.map(([worth, it]) => [worth / all, it]), shares, height, contrast, lines, S, ways, join };
}
/** What an output is called. */
const output = (r) => {
  const m = momentum(r);
  return `${signed(m, 0, "+")}ħk`.replace("1ħ", "ħ");
};

export class Puzzle {
  t = 0; // turns of the last pulse's phase
  constructor(params) {
    this.params = params;
    this.benches = {}; // the player's pulses, level by level
    this.solved = {};
    this.held = null;
    this.chosen = null;
    this.show = params.level === 1 && params.bench === "yours"; // until somebody touches it, the first level closes and opens by itself
  }
  get level() {
    return levelOf(this.params);
  }
  get own() {
    const { level } = this;
    return (this.benches[this.params.level] ??= [...level.given, ...(level.start ?? [])].map((it) => ({ ...it, id: (this.count = (this.count ?? 0) + 1) })));
  }
  set own(list) {
    this.benches[this.params.level] = list;
  }
  get answering() {
    return this.params.bench === "answer" || this.show;
  }
  get duration() {
    return this.answering ? this.level.answer.duration : this.params.duration;
  }
  get ladder() {
    return ladderFor(this.level, this.duration, this.level.spread ?? this.params.spread);
  }
  /** The pulses in use, in order. */
  get pulses() {
    if (!this.answering) return this.own.toSorted(byTime);
    const list = [...this.level.given, ...this.level.answer.pulses].sort(byTime);
    // The show slides the last pulse through the place where the clouds meet.
    if (this.show) list.push({ ...list.pop(), t: this.level.answer.pulses.at(-1).t + 170 * sin((TAU * this.t) / 6) ** 3 });
    return list;
  }
  set(params, changed) {
    this.params = params;
    if (changed.includes("level")) {
      this.held = this.chosen = null;
      this.show = false;
      this.#settle();
    }
    if (changed.includes("bench")) this.show = false;
    if (changed.includes("duration")) this.#settle();
    return true;
  }
  seek(t) {
    this.t = t;
  }
  advance(by) {
    this.t += by;
  }
  // --- what a hand can do ---
  /** How many of a kind are left to place. */
  left(kind) {
    return this.level.left[kind] - this.own.filter((it) => it.kind === kind && !it.fixed).length;
  }
  /** The time nearest to `t` at which a pulse can be, or null: apart from the others, and while there is light. */
  nearest(t, id = null) {
    const { level, own } = this;
    const { duration } = this.params;
    const gap = BENCH.apart * duration;
    const ends = own.filter((it) => it.fixed).map((it) => it.t);
    const low = level.pairs ? BENCH.first + gap : ends.length ? min(...ends) : 60;
    const high = ends.length > 1 ? max(...ends) : level.start ? BENCH.to - 60 : BENCH.last;
    const shut = own.filter((it) => it.id !== id).map((it) => [it.t - gap, it.t + gap]);
    if (level.dark) shut.push([level.dark[0] - duration, level.dark[1] + duration]);
    const open = (v) => v >= low - 1e-9 && v <= high + 1e-9 && shut.every(([a, b]) => v <= a + 1e-9 || v >= b - 1e-9);
    const places = [min(max(t, low), high), low, high, ...shut.flat()].filter(open);
    return places.length ? places.reduce((a, b) => (abs(b - t) < abs(a - t) ? b : a)) : null;
  }
  /** Keeps the pulses apart when they get longer. */
  #settle() {
    const all = this.own.toSorted(byTime);
    this.own = all.filter((it) => it.fixed);
    for (const it of all) {
      if (it.fixed) continue;
      const t = this.nearest(it.t);
      if (t !== null) this.own = [...this.own, { ...it, t }];
    }
  }
  /** The pair of rungs that a pulse at this place joins: the cloud nearest to it and the next rung on that side of it. */
  #aim(t, x, id) {
    if (!this.level.rungs || x === null) return 0;
    const before = this.own.filter((it) => it.t < t && it.id !== id).sort(byTime);
    return aimed(this.ladder.ways([0], before, 0.02).map((it) => [it.rungs.at(-1), this.ladder.where(it, before, before[0]?.t ?? BENCH.first, t)]), x);
  }
  #start() {
    this.show = false;
  }
  /** A press at the time `t` and the height `x`: takes hold of a pulse within `reach` µs, or puts one there. */
  grab(kind, t, x, reach) {
    this.#start();
    const near = this.own.filter((it) => !it.fixed).reduce((best, it) => (abs(it.t - t) < (best ? abs(best.t - t) : reach) ? it : best), null);
    if (kind === "remove") {
      if (near) this.remove(near.id);
      return;
    }
    if (near) this.held = { id: near.id, from: t - near.t, x }; // it keeps its pair until it is dragged up or down
    else this.place(kind, t, x);
    if (this.held) this.chosen = this.held.id;
  }
  place(kind, t, x) {
    const use = this.left(kind) > 0 ? kind : ["mirror", "splitter"].find((it) => this.left(it) > 0);
    if (!use) return;
    const to = this.nearest(t);
    if (to === null) return;
    const id = (this.count = (this.count ?? 0) + 1);
    this.own = [...this.own, { kind: use, t: to, pair: this.#aim(to, x), id }];
    this.held = { id, from: 0, x: null };
    this.chosen = id;
  }
  drag(t, x) {
    if (!this.held) return;
    const { id, from, x: was } = this.held;
    const aims = x !== null && (was === null || abs(x - was) > STIFF);
    if (aims) this.held.x = null;
    this.#move(id, t - from, aims ? x : null);
  }
  drop() {
    this.held = null;
  }
  #move(id, t, x = null) {
    const to = this.nearest(t, id);
    if (to === null) return;
    const pair = x === null ? null : this.#aim(to, x, id);
    this.own = this.own.map((it) => (it.id === id ? { ...it, t: to, pair: pair ?? it.pair } : it));
  }
  remove(id = this.chosen) {
    this.own = this.own.filter((it) => it.id !== id || it.fixed);
    if (this.chosen === id) this.chosen = this.held = null;
  }
  clear() {
    this.#start();
    this.chosen = this.held = null;
    delete this.benches[this.params.level];
    if (this.level.start) this.own = [];
  }
  /** Keys: a step in time for the chosen pulse, another pair of rungs for it, or the next pulse. */
  nudge(by) {
    this.#start();
    const it = this.own.find(({ id }) => id === this.chosen);
    if (it) this.#move(it.id, it.t + by);
  }
  climb(by) {
    if (!this.level.rungs) return;
    this.own = this.own.map((it) => (it.id === this.chosen ? { ...it, pair: min(max(it.pair + by, RUNGS.low), RUNGS.high - 1) } : it));
  }
  next(by) {
    const list = this.own.filter((it) => !it.fixed).sort(byTime);
    if (list.length) this.chosen = list[(list.findIndex(({ id }) => id === this.chosen) + by + list.length) % list.length].id;
  }
  /** Puts a pulse in the middle of the longest stretch without one. */
  insert(kind) {
    this.#start();
    const times = [...this.own.map((it) => it.t), BENCH.first, BENCH.last].sort((a, b) => a - b);
    let [best, middle] = [0, 1500];
    times.forEach((t, i) => { if (i && t - times[i - 1] > best) [best, middle] = [t - times[i - 1], (t + times[i - 1]) / 2]; });
    this.place(kind, middle, null);
    this.held = null;
  }

  /** The picture of the cloud: brightness and phase by place and time. All but the part after the last pulse is kept while only its phase moves. */
  #picture(it, phase) {
    const { columns, from, to } = BENCH;
    const { ladder, pulses, sources, pairs, birth } = it;
    const by = (to - from) / columns;
    const time = (c) => from + (c + 0.5) * by;
    const film = (cloud, first, end, worth) => end > first && ladder.look(cloud, time(first), it.map, first, sqrt(worth), { by, count: end - first, all: it.all });
    // Where a cloud flies so far off that it would come back in on the other side, the picture is worked out on more of space.
    const far = max(...it.ways.map((way) => max(...[...pulses.map((p) => p.t), to].map((t) => abs(ladder.where(way, pulses, birth, t))))));
    it.all ??= ladder.fine > 1 && far > ladder.window - MOST - 60;
    const N = (it.points = ladder.points * (it.all ? ladder.fine : 1));
    if (!it.map) {
      it.map = new Float32Array(3 * N * columns);
      it.flown = sources.map(([worth, cloud]) => [worth, ladder.fly(cloud, pulses)]);
      // The first column after each pulse. What comes before a collision is left dark.
      const after = (t) => min(max(Math.ceil((t - from) / by - 0.5), 0), columns);
      const cuts = [pairs ? after(birth) : 0, ...pulses.map((p) => after(p.t))];
      it.after = pulses.length ? cuts.at(-1) : columns;
      for (const [worth, all] of it.flown) all.forEach((cloud, i) => i < max(pulses.length, 1) && film(cloud, cuts[i], cuts[i + 1] ?? columns, worth));
    }
    if (it.phase !== phase && pulses.length) {
      it.phase = phase;
      it.map.fill(0, 3 * N * it.after);
      for (const [worth, all] of it.flown) film(ladder.hit(all.at(-2), pulses.at(-1), phase), it.after, columns, worth);
    }
    return it.map;
  }
  frame() {
    const { level, params, show, chosen, held, duration, ladder } = this;
    const { pulses } = this;
    const noise = ((params.noise ?? 0) * PI) / 180;
    const key = JSON.stringify([params.level, noise, duration, level.spread ?? params.spread, pulses.map(({ kind, t, pair }) => [kind, t, pair])]);
    if (this.it?.key !== key) this.it = { ...arrange(ladder, pulses, { ...level, noise }), key };
    const { it } = this;
    const phase = TAU * (this.t % 1);
    const { S, height, join, ways, birth } = it;
    const value = level.pairs ? S : height;
    const limits = (level.least === undefined || (join && abs(join.fall) >= level.least)) && (level.most === undefined || (join && abs(join.fall) <= level.most));
    const closed = level.goal !== undefined && value >= level.goal;
    const parted = Boolean(join && join.widest >= BENCH.part);
    const won = closed && parted && limits;
    if (won && !this.answering) this.solved[params.level] = true;
    const shares = it.shares(phase);
    const outs = shares.map((share, i) => ({ rung: i + RUNGS.low, share })).filter(({ share }, i) => share > 0.03 || it.lines.some(([name]) => name === output(i + RUNGS.low)));
    const marks = [...new Set([birth, ...pulses.map((p) => p.t), BENCH.to])].filter((t) => t >= birth);
    const lines = ways.map((w) => ({ weight: w.weight, rungs: w.rungs, points: marks.map((t) => [t, ladder.where(w, pulses, birth, t)]) }));
    const data = this.#picture(it, phase).slice();
    return {
      data, spare: [data], points: it.points, dx: ladder.dx, extent: extent(level, lines), peak: ladder.dx / (sqrt(TAU) * ladder.size),
      pulses: pulses.map((p) => ({ kind: p.kind, t: p.t, pair: p.pair, fixed: Boolean(p.fixed), id: p.id ?? null })), chosen, held: held !== null, birth, lines,
      left: { mirror: this.left("mirror"), splitter: this.left("splitter") }, outs, phase, show, answering: this.answering, duration,
      height, contrast: it.contrast, S, gap: join ? join.gap : null, fall: join ? join.fall : null, fringe: it.lines, value, closed, parted, widest: join ? join.widest : null, won, solved: { ...this.solved },
      size: cloudSize(ladder, pulses.at(-1)?.t ?? birth, level.pairs ? birth : 0), lost: max(1 - shares.reduce((a, b) => a + b, 0), 0),
      rabi: { mirror: ladder.rabi("mirror"), splitter: ladder.rabi("splitter") }, recoil: ladder.recoil,
    };
  }
}
/** The width of a cloud in µm that has spread since it was smallest. */
const cloudSize = (ladder, t, from) => hypot(ladder.size, (2 * ladder.sigma * ladder.rate * (t - from)) / ladder.k);
/** Which pair a pulse at the height `x` joins, for clouds [rung, height]. */
function aimed(clouds, x) {
  if (!clouds.length) return 0;
  const [r, y] = clouds.reduce((a, b) => (abs(b[1] - x) < abs(a[1] - x) ? b : a));
  return min(max(x >= y ? r : r - 1, RUNGS.low), RUNGS.high - 1);
}
/** The part of space that shows: the same through a level, and on the wide ones as much as the clouds need, in steps. */
function extent(level, lines) {
  let [low, high] = [-130, 130];
  if (level.rungs) {
    for (const { weight, points } of lines) {
      if (weight < 0.02) continue;
      for (const [, x] of points) [low, high] = [min(low, x - 15), max(high, x + 15)];
    }
  }
  const snap = (v) => min(Math.ceil(v / 50 - 0.6) * 50 + 30, MOST);
  return { x0: BENCH.from, x1: BENCH.to, y0: -snap(-low), y1: snap(high) };
}

// --- where things go -----------------------------------------------------------------------------------------------------------------
/** Time goes to the right, or down where the picture is taller than it is wide. */
function lay({ x0, x1, y0, y1 }, { w, h, room = 0, head = 0 }) {
  const turned = h > 1.15 * w;
  const small = w < 560; // words take two lines
  const top = (head ? head + 14 : 10) + (small ? 38 : 24);
  const base = h - (room ? room + 12 : 6);
  const box = turned ? [40, top, w - 52, base - top - 46] : [12, top, w - 24 - (small ? 58 : 84), base - top - 38];
  const [left, up, wideness, tall] = box;
  const put = turned
    ? (t, x) => [left + ((x - y0) / (y1 - y0)) * wideness, up + ((t - x0) / (x1 - x0)) * tall]
    : (t, x) => [left + ((t - x0) / (x1 - x0)) * wideness, up + ((y1 - x) / (y1 - y0)) * tall];
  const find = turned
    ? (px, py) => [x0 + ((py - up) / tall) * (x1 - x0), y0 + ((px - left) / wideness) * (y1 - y0)]
    : (px, py) => [x0 + ((px - left) / wideness) * (x1 - x0), y1 - ((py - up) / tall) * (y1 - y0)];
  return {
    turned, small, at: box, put, find, perPoint: (x1 - x0) / (turned ? tall : wideness), // µs
    over: (px, py) => px >= left && py >= up && px <= left + wideness && py <= up + tall,
    inside: (px, py) => px >= left - (turned ? 30 : 6) && py >= up - 6 && px <= left + wideness + (turned ? 6 : 0) && py <= up + tall + (turned ? 0 : 38),
  };
}

// --- hands ---------------------------------------------------------------------------------------------------------------------------
const hand = {
  cursor: "crosshair",
  down(p, state, view) {
    const on = lay(state.frame.extent, state);
    if (!on.inside(p.x, p.y)) return false;
    const [t, x] = on.find(p.x, p.y);
    if (state.params.bench !== "yours") view.set({ bench: "yours" });
    view.act("grab", state.params.tool, t, on.over(p.x, p.y) ? x : null, (p.touch ? 22 : 10) * on.perPoint);
    state.keep.cursor = null;
    return true;
  },
  move(p, state, view) {
    const on = lay(state.frame.extent, state);
    const [t, x] = on.find(p.x, p.y);
    view.act("drag", t, on.over(p.x, p.y) ? x : null); // by its handle it only moves in time
    return true;
  },
  up(p, state, view) {
    view.act("drop");
    return true;
  },
  cancel(p, state, view) {
    view.act("drop");
    return true;
  },
  over(p, state) {
    const on = lay(state.frame.extent, state);
    state.keep.cursor = on.inside(p.x, p.y) ? on.find(p.x, p.y) : null;
    return true;
  },
  leave(p, { keep }) {
    keep.cursor = null;
    return true;
  },
  /** Arrow keys move the chosen pulse by a microsecond, or to other clouds. Brackets choose another, Enter puts one in, Delete takes it out. */
  key(name, state, view) {
    const { turned } = lay(state.frame.extent, state);
    const { tool } = state.params;
    const along = { [turned ? "ArrowUp" : "ArrowLeft"]: -1, [turned ? "ArrowDown" : "ArrowRight"]: 1 }[name];
    const across = { [turned ? "ArrowLeft" : "ArrowDown"]: -1, [turned ? "ArrowRight" : "ArrowUp"]: 1 }[name];
    if (state.params.bench !== "yours" && (along || name === "Enter")) view.set({ bench: "yours" });
    if (along) view.act("nudge", along);
    else if (across) view.act("climb", across);
    else if (name === "[" || name === "]") view.act("next", name === "]" ? 1 : -1);
    else if (name === "Enter") view.act("insert", tool === "remove" ? "mirror" : tool);
    else if (name === "Delete" || name === "Backspace") view.act("remove");
    else return false;
    return true;
  },
};

// --- the picture ----------------------------------------------------------------------------------------------------------------------
/** A few words on the picture itself: what to do, or how far off the last pulse is. */
function hint(f, params) {
  const level = levelOf(params);
  if (f.show) return "Press to place your own pulses";
  if (f.won || f.answering) return "";
  const { gap, size, pulses, left } = f;
  const all = left.mirror + left.splitter === 0;
  if (f.closed && !f.parted) return `Let the clouds get ${BENCH.part} µm apart first`;
  const last = pulses.at(-1);
  if (gap === null || (last.fixed && !all)) return level.hint;
  return abs(gap) > size / 2 && last.kind === "splitter" ? `${near2(abs(gap))} µm apart on the last pulse: they have ${gap > 0 ? "already crossed" : "yet to meet"}` : level.hint;
}
/** Words within `wide`, line under line. */
function wrapped(c, text, x, y, wide) {
  let line = "";
  for (const word of text.split(" ")) {
    if (line && c.measureText(`${line} ${word}`).width > wide) {
      c.fillText(line, x, y);
      [line, y] = [word, y + 17];
    } else line = line ? `${line} ${word}` : word;
  }
  c.fillText(line, x, y);
}

/** The mark at the end of a pulse: full for a mirror, half full for a beam splitter. */
function badge(c, x, y, r, { kind, fixed: still }, theme, turned) {
  disc(c, x, y, r, theme.paper, null);
  if (kind === "mirror") disc(c, x, y, r, theme.ink);
  else {
    c.beginPath();
    c.arc(x, y, r, turned ? -PI / 2 : 0, turned ? PI / 2 : PI);
    c.closePath();
    c.fillStyle = theme.ink;
    c.fill();
  }
  disc(c, x, y, r, null, still ? theme.soft : theme.ink, 1.5);
}
const want = ({ goal, pairs }) => (pairs ? goal.toFixed(1) : `${round(100 * goal)}%`);
const reached = (value, { pairs }) => (pairs ? value.toFixed(2) : percent(value));

function draw(c, state) {
  const { frame: f, params, theme, keep, w } = state;
  const level = levelOf(params);
  const on = lay(f.extent, state);
  const { at: [left, up, wideness, tall], put, turned, small } = on;
  const { light, ground } = theme;
  const { points: N, dx, data } = f;
  const { columns } = BENCH;
  const low = Math.floor(f.extent.y0 / dx) + N / 2;
  const rows = Math.ceil((f.extent.y1 - f.extent.y0) / dx);
  const [width, height] = turned ? [rows, columns] : [columns, rows];
  const gain = light ? 5 : 3;
  pixels(c, {
    width, height, at: on.at, keep: (keep.sheet ??= {}),
    fill: (out) => {
      for (let i = 0; i < columns; i++) {
        for (let j = 0; j < rows; j++) {
          const p = 4 * (turned ? i * width + j : (rows - 1 - j) * width + i);
          const q = 3 * (i * N + min(max(low + j, 0), N - 1));
          const d = data[q];
          out[p + 3] = 255;
          if (d < 1e-9) {
            for (let k = 0; k < 3; k++) out[p + k] = theme.tone(k, 0);
            continue;
          }
          const [a, b] = [data[q + 1], data[q + 2]];
          const shown = 1 - Math.exp(-gain * (d / f.peak) ** 0.8);
          const pure = min(hypot(a, b) / d, 1); // less where clouds of other phases cross
          const hue = 3 * ((round((atan2(b, a) * HUES) / TAU) + HUES) % HUES);
          for (let k = 0; k < 3; k++) out[p + k] = shade(ground[k] * (1 - shown) + (light ? 0.88 : 1) * shown * (pure * hues[hue + k] + (1 - pure) * 0.5));
        }
      }
    },
  });
  c.save();
  c.beginPath();
  c.rect(left, up, wideness, tall);
  c.clip();
  if (level.dark) {
    const [a, b] = [put(level.dark[0], f.extent.y1), put(level.dark[1], f.extent.y0)];
    const [x, y, u, v] = [min(a[0], b[0]), min(a[1], b[1]), max(a[0], b[0]), max(a[1], b[1])];
    c.fillStyle = theme.veil(0.07);
    c.fillRect(x, y, u - x, v - y);
    c.font = `13px ${SANS}`;
    c.fillStyle = theme.soft;
    c.textAlign = "center";
    c.fillText("laser off", (x + u) / 2, turned ? (y + v) / 2 : y + 18);
  }
  // The pulses, as wide as they last, and a dot on each cloud that they turn.
  const line = (t) => [put(t, f.extent.y0), put(t, f.extent.y1)];
  f.pulses.forEach((it) => {
    const mine = it.id !== null && it.id === f.chosen;
    polyline(c, line(it.t), theme.veil(mine ? 0.5 : 0.26), max(f.duration / on.perPoint, 1.5));
    const seen = new Set();
    f.lines.forEach(({ weight, points, rungs }) => {
      const i = f.pulses.indexOf(it);
      const x = points.find(([t]) => t === it.t)?.[1];
      if (weight < 0.02 || x === undefined || (rungs[i] !== it.pair && rungs[i] !== it.pair + 1) || seen.has(round(x))) return;
      seen.add(round(x));
      disc(c, ...put(it.t, x), 3.5, theme.strong, theme.paper, 1);
    });
  });
  if (level.pairs) disc(c, ...put(f.birth, 0), 7, null, theme.strong, 2);
  const { cursor } = keep;
  if (cursor && params.tool !== "remove" && !f.held) {
    const [t, x] = cursor;
    polyline(c, line(t), theme.veil(0.35), 1, [4, 5]);
    if (level.rungs) {
      const clouds = f.lines.filter((l) => l.weight > 0.02).map(({ points, rungs }) => {
        const i = max(points.findLastIndex(([s]) => s <= t), 0);
        const [s, y] = points[i];
        const r = rungs[f.pulses.filter((it) => it.t < t).length];
        return [r, y + momentum(r) * f.recoil * (t - s)];
      });
      if (clouds.length) {
        const pair = aimed(clouds, x);
        c.font = `13px ${SANS}`;
        c.fillStyle = theme.ink;
        c.textAlign = "left";
        const [a, b] = put(t, x);
        c.fillText(`${output(pair)} ↔ ${output(pair + 1)}`, min(a + 12, left + wideness - 96), b - 10);
      }
    }
  }
  c.restore();
  const words = state.still ? "" : hint(f, params);
  if (words) {
    c.font = `13px ${SANS}`;
    c.textAlign = "left";
    c.fillStyle = theme.ink;
    wrapped(c, words, left + 10, up + 20, wideness - 20);
  }
  c.strokeStyle = theme.line;
  c.lineWidth = 1;
  c.strokeRect(left, up, wideness, tall);

  // Handles, and the time, along the edge.
  c.font = `13px ${SANS}`;
  c.textBaseline = "middle";
  f.pulses.forEach((it) => {
    const [a, b] = turned ? [left - 14, put(it.t, 0)[1]] : [put(it.t, 0)[0], up + tall + 14];
    if (it.id !== null && it.id === f.chosen) disc(c, a, b, 11, null, theme.strong, 2);
    badge(c, a, b, 7, it, theme, turned);
  });
  c.fillStyle = theme.soft;
  for (const ms of [0, 1, 2, 3]) {
    const [a, b] = put(1000 * ms, 0);
    c.textAlign = turned ? "right" : "center";
    if (turned) c.fillText(String(ms), left - 27, b);
    else c.fillText(ms === 3 ? "3 ms" : String(ms), a, up + tall + 31);
  }
  // The outputs, with what is in them now.
  c.textAlign = turned ? "center" : "left";
  const ends = f.outs.map((it) => {
    const y = f.lines.filter((l) => l.rungs.at(-1) === it.rung).sort((a, b) => b.weight - a.weight)[0]?.points.at(-1)[1] ?? 0;
    return { ...it, at: min(max(y, f.extent.y0 + 12), f.extent.y1 - 12) };
  }).sort((a, b) => a.at - b.at);
  const step = turned ? 74 : 44;
  let last = -Infinity;
  const spots = ends.map((it) => {
    const spot = turned ? put(BENCH.to, it.at)[0] : -put(BENCH.to, it.at)[1];
    last = max(spot, last + step);
    return last;
  });
  spots.reduceRight((next, spot, i) => (spots[i] = min(spot, next - step)), (turned ? left + wideness - 26 : -up - 16) + step);
  ends.forEach((it, i) => {
    const [a, b] = turned ? [spots[i], up + tall + 14] : [left + wideness + 10, -spots[i]];
    c.fillStyle = theme.soft;
    c.fillText(output(it.rung), a, b - (turned ? 0 : 9));
    c.fillStyle = theme.ink;
    c.fillText(`${round(100 * it.share)}%`, a, b + (turned ? 17 : 8));
    c.fillStyle = theme.strong;
    c.fillRect(turned ? a - 20 * min(it.share, 1) : a, b + (turned ? 27 : 18), 40 * min(it.share, 1), 3);
  });

  // The level, how far it is, and what is left to place.
  c.textBaseline = "alphabetic";
  c.textAlign = "left";
  c.fillStyle = theme.ink;
  c.font = `15px ${SANS}`;
  const kinds = [["mirror", "mirror"], ["splitter", "splitter"]].filter(([k]) => Number.isFinite(f.left[k]) && f.left[k] > 0).map(([k, name]) => `${f.left[k]} ${name}${f.left[k] > 1 ? "s" : ""}`);
  const first = `${level.name}: ${level.pairs ? "S" : "fringe"} ${reached(f.value, level)}${level.goal === undefined ? "" : f.won ? ", closed" : ` of ${want(level)}`}`;
  const limit = level.least ?? level.most;
  const second = [limit === undefined ? null : `gravity ${f.fall === null ? "–" : round(abs(f.fall))} of ${level.least ? "at least" : "at most"} ${limit} rad`, f.answering || !kinds.length ? null : `left: ${kinds.join(", ")}`].filter(Boolean).join(" · ");
  const [x, y] = [turned ? 12 : left, up - (small ? 24 : 9)];
  c.fillText(first, x, y);
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  if (small) c.fillText(second, x, y + 17);
  else {
    c.textAlign = "right";
    c.fillText(second, turned ? w - 12 : left + wideness, y);
  }
}

/** The shares in the outputs over a whole turn of the last pulse's phase. */
function chart(c, { frame: { fringe, phase }, w, h, theme }) {
  const y = (v) => h - 18 - v * (h - 26);
  polyline(c, [[0, y(0)], [w, y(0)]], theme.rule, 1);
  polyline(c, [[0, y(1)], [w, y(1)]], theme.line, 1, [3, 4]);
  const styles = [[theme.strong, 2.25, []], [theme.soft, 2, [6, 4]], [theme.bar, 1.5, [2, 4]]];
  fringe.forEach(([, line], i) => {
    polyline(c, line.map((v, k) => [(k / LOOKS) * w, y(v)]), ...styles[i]);
    const k = min((phase / TAU) * LOOKS, LOOKS - 1e-6);
    const j = Math.floor(k);
    disc(c, (k / LOOKS) * w, y(line[j] + (k - j) * (line[j + 1] - line[j])), 3.5, styles[i][0]);
  });
  c.font = `12px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "left";
  c.fillText("0", 2, h - 4);
  c.textAlign = "right";
  c.fillText("one turn", w - 2, h - 4);
}

// --- in words ---------------------------------------------------------------------------------------------------------------------------
const ms = (t) => (t / 1000).toFixed(3);
const near2 = (v) => (v < 9.95 ? v.toFixed(1) : String(round(v)));
function story(f, params) {
  const level = levelOf(params);
  const { left, gap, size, closed, won, pulses, show, answering } = f;
  if (show) return "The last pulse slides to and fro. Where the two clouds meet on it, the phase of its light sends the atoms up or down. Elsewhere it does nothing. Press on the picture to place your own.";
  const placed = pulses.some((it) => !it.fixed);
  const last = pulses.at(-1);
  if (won) return `Closed. ${level.done}${answering ? "" : params.level < LEVELS.length ? " On to the next level." : ""}`;
  if (!placed) return level.words;
  if (level.goal === undefined) return `${level.words} ${gap === null ? "Nothing meets on the last pulse." : `On the last pulse the clouds are ${near2(abs(gap))} µm apart.`}`;
  if (closed && !f.parted) return `The atoms swing with the phase, but the clouds were never more than ${near2(f.widest ?? 0)} µm apart. That is one longer pulse in two parts, not a loop. Let them part by at least ${BENCH.part} µm.`;
  if (closed) return level.least ? `The loop is closed, but gravity writes only ${round(abs(f.fall))} rad. Keep the clouds further apart, for longer.` : `The loop is closed, but gravity writes ${round(abs(f.fall))} rad. Slide both mirrors together.`;
  if (left.mirror + left.splitter > 0 && pulses.length < 2 + level.given.length) return level.words;
  if (gap === null && left.mirror + left.splitter > 0) return level.words;
  if (gap === null) return "The last pulse finds clouds in only one of the two momentum states that it joins. There is nothing for it to bring together.";
  if (last.kind === "mirror") return "The last pulse is a mirror. It turns every cloud around and mixes nothing. A loop closes on a beam splitter.";
  if (abs(gap) > size / 2) return `The clouds pass ${near2(abs(gap))} µm from each other on the last pulse, and each is ${near2(size)} µm wide. They have ${gap > 0 ? "already crossed" : "yet to meet"}.`;
  return f.duration > 12 ? "The clouds meet, but these pulses are too slow for the faster and slower atoms. Shorter ones take more of the cloud along." : "The clouds meet, but too many atoms went another way. Look for a way with fewer losses, or another duration.";
}

export default define({
  name: "interferometer",
  title: "Close the interferometer",
  tab: "Interferometer",
  shape: "full",
  kind: "games",
  line: "Place pulses of light so that the halves of an atom cloud meet and interfere.",
  thumb: { from: 0, to: 6, seconds: 8, width: 560, fade: 0 },
  modes: "tool",
  conventions: ["rabi"],
  params: {
    tool: choice("What a press puts in", [["mirror", "Mirror"], ["splitter", "Beam splitter"], ["remove", "Remove"]], "mirror", { look: true }),
    level: choice("Level", LEVELS.map(({ name }, i) => [i + 1, `${i + 1}. ${name}`]), 1),
    bench: choice("Pulses", [["yours", "Yours"], ["answer", "A worked answer"]], "yours"),
    duration: range("Duration of a pulse, full width at half maximum", [5, 60, 1], 20, { text: (v) => `${v} µs`, off: (p) => p.bench === "answer" }),
    spread: range("Velocity spread of the cloud, rms", [1, 8, 0.5], 2, { text: (v) => `${v} mm/s`, when: (p) => levelOf(p).spread === null }),
    noise: range("Phase of the last pulse is out by, rms", [0, 60, 1], 0, {
      advanced: true, exact: true, unit: "°", text: (v) => `${Math.round(v)}°`, note: "The light's phase trembles from one run to the next, which washes out the fringe. The picture is of a single run. With too much of it a level cannot be won.",
    }),
  },
  clock: { unit: "turns", step: 0.05, pace: () => BENCH.pace },
  still: 0.3,
  heavy: true,
  simulate: (params) => new Puzzle(params),
  readings: ({ height, contrast, S, gap, fall, won, solved }) => ({ fringe: height, contrast, S, gap, gravity: fall, closed: +won, solved: Object.keys(solved).length }),
  again: { label: "Clear", act: "clear", play: true },
  buttons: [
    { label: "Next level", set: ({ level }) => ({ level: (level % LEVELS.length) + 1, bench: "yours" }), play: true },
  ],
  pictures: {
    stage: canvas(draw, {
      hand,
      hint: null,
      label: "A cloud of atoms in space and time. Pulses of light cross the picture where they are fired, and split the cloud or turn it around. Press to place a pulse, and drag it along. With the keyboard, Enter places one, the arrow keys move it, square brackets choose another and Delete takes it out.",
    }),
    chart: canvas(chart, { label: "The share of atoms in each output, over a whole turn of the last pulse's phase" }),
  },
  sound: {
    says: "Two notes that keep ticking, one for each main output, each as loud as its share of the atoms. While nothing interferes they stay even. Once the halves meet, they take turns, and the better the loop is closed the more completely one goes silent while the other is loud. Rising notes say that a level is closed.",
    hear: ({ frame, t }, was) => {
      const out = [];
      const [low, high] = [0, 1].map((rung) => frame.outs.find((it) => it.rung === rung)?.share ?? 0);
      for (let k = floor(TICKS * was.t + 1e-9) + 1; k <= TICKS * t + 1e-9; k++) {
        [low, high].forEach((share, i) => share > 0.01 && out.push({ body: "tick", pitch: i ? 660 : 440, seconds: 0.16, loud: 0.32 * share, side: i ? 0.5 : -0.5, t: k / TICKS }));
      }
      return frame.won && !was.frame.won && !frame.answering ? [...out, ...inTurn([523, 659, 784, 1047], { loud: 0.2, seconds: 0.6 })] : out;
    },
  },
  words: [
    "Time runs one way and height the other. The light fills the whole picture at once: a full mark turns clouds around, a half full one splits them. Press to place a pulse and drag it into place, or move it by a microsecond with the arrow keys.",
    STORY,
    "The phase of the last pulse turns all the time. Once the halves meet on it, the outputs blink in turn. The height of that fringe, as a share of all atoms, is what counts.",
  ],
  tell: (f, params, say) => {
    const level = levelOf(params);
    const names = f.fringe.map(([name]) => name);
    return {
      story: story(f, params),
      figure: level.pairs ? [f.S.toFixed(2), `S from four settings, all pairs counted. Wanted ${want(level)}. Local accounts stop at 2`] : [percent(f.height), level.goal ? `fringe height, wanted ${want(level)}` : "fringe height"],
      bar: { value: level.pairs ? f.S / (2 * SQRT2) : f.height, mark: level.goal === undefined ? null : level.pairs ? level.goal / (2 * SQRT2) : level.goal },
      key: names.length ? `Share of ${level.pairs ? "pairs" : "atoms"} against the last pulse's phase. ${names.map((n, i) => `${["Line", "Dashed", "Dotted"][i]}: ${n.replace(/^[+−0-9]*ħk$/, (it) => `$${it.replace("ħ", "\\hbar ")}$`)}`).join(". ")}.` : "",
      rows: [
        ["Levels closed", `${Object.keys(f.solved).length} of ${LEVELS.length - 1}`],
        ["Contrast of that output", level.pairs ? null : percent(f.contrast)],
        ["Visibility among pairs in the main outputs", level.pairs ? percent(f.contrast) : null],
        ["Clouds apart on the last pulse", f.gap === null ? "–" : `${near2(abs(f.gap))} µm`],
        ["Width of a cloud there, rms", `${near2(f.size)} µm`],
        ["Furthest apart on the way", f.widest === null ? "–" : `${near2(f.widest)} µm`],
        ["Phase that gravity writes", level.pairs ? null : f.fall === null ? "–" : `${round(abs(f.fall))} rad`],
        ["Atoms in other momentum states", percent(1 - f.outs.reduce((s, { share }) => s + share, 0))],
        ["Duration of a pulse", `${f.duration} µs`],
        [`Peak Rabi frequency $\\Omega/2\\pi$, mirror, ${say.called("rabi")}`, `${say.as("rabi", f.rabi.mirror).toFixed(1)} kHz`],
        [`Peak Rabi frequency $\\Omega/2\\pi$, splitter, ${say.called("rabi")}`, `${say.as("rabi", f.rabi.splitter).toFixed(1)} kHz`],
        ["Velocity spread of the cloud", `${level.spread ?? params.spread} mm/s`],
        ["Times of the pulses", f.pulses.length ? f.pulses.map(({ t }) => ms(t)).join(", ") + " ms" : "–"],
      ],
    };
  },
  notes: [
    ["What is computed", "The Schrödinger equation of one atom in one dimension. A pulse is a matrix between momentum states, integrated through its Gaussian envelope for each velocity in the cloud, with every order of diffraction kept that could matter. So pulses that are too long for the cloud, or short enough to leak, do what they would. Between pulses each state only turns its phase. The fringe is what is left after the cloud's velocities are averaged over."],
    ["The numbers", "Metastable helium-4 and first-order Bragg pulses from two beams at 1083 nm that cross at 90°. One kick is $2\\hbar k$, or 130 mm/s, so clouds that differ by one move 130 µm apart in a millisecond. The strength of each pulse is set for an atom at rest in its lattice: a mirror for as many atoms as possible, a beam splitter for half."],
    ["The picture", "It falls with the cloud, and rises with half of the first kick. Colour is the phase of the wave's envelope and brightness follows its size. The cloud starts as small as its spread of velocities allows. A real one is larger, which would blur the picture and leave the fringe as it is, because the outputs are told apart by momentum. Fringes between clouds that cross are 0.8 µm apart or less and are not drawn."],
    ["Gravity", "The beams' frequencies follow the fall, as in a gravimeter, so every pulse stays on resonance. The phase given is what falling along the lattice would add if they did not: $kgT^2$ for one loop, where $\\hbar k$ is the momentum that a pulse hands over. The fringe scan leaves it out, because a phase that is the same for every atom only shifts the fringe."],
    ["Pairs", "The two atoms leave one place with opposite momenta, in both ways at once, and each has a velocity spread of its own. They are helium-4 both, and the same pulses act on both. The last pulse's phase is turned for one of them only. The picture shows that atom, given that the other came out going up. $S$ is worked out from all four correlations of a CHSH test, with two phases a quarter turn apart for each atom, at the best of them. An atom that ends up in neither main output counts as 0, so no pair is left out and the bound of 2 holds as it is. That is for detectors that miss nothing. In a lab, pairs are lost, and either the lost ones are counted or fair sampling has to be assumed."],
    ["What is left out", "Interactions between atoms, uneven light, noise of the laser apart from what the advanced settings give the last pulse, and losses of any kind. Pulses stay three durations apart, so that they hardly overlap. Real loops do worse than these."],
  ],
});
