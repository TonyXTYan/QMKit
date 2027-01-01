// One double slit, told in four ways side by side: Copenhagen, many worlds, pilot wave and QBism. The dots are drawn once, by Born's rule, and
// all four pictures show that one list. What differs is what each says went on before a dot, and what the dot is.

import { phaseColour } from "./kit/colour.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, SERIF, count, disc, pixels, polyline } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";
import { Phases, prior } from "./parts/bets.js";
import { branch, pile, stretch, weigh, within } from "./parts/branches.js";
import { SlitWave } from "./parts/slit-paths.js";
import { ANY } from "./parts/units.js";

/** Half of the screen, how far the picture goes in front of the slits, and for how many dots there is room on it. */
export const SCREEN = { reach: 12, before: 2.6, room: 2500, bins: 48 };
const { reach: REACH, before: BEFORE, room: ROOM, bins: BINS } = SCREEN;
/** A pass: the particle that is followed lands at `land`, and the others of the same pass one by one until `last`. */
export const PASS = { land: 0.6, last: 0.92 };
const LENGTH = 1.7; // of the wave train that is drawn, as a standard deviation
const NEAR = 1e-3; // how close to its dot a path has to end
const TREE = { few: 4, more: 6 }; // landings that the tree of branches goes back, among the four pictures and alone
const CUTS = { least: 3, most: 25 }; // stretches that the screen can be cut into
const FINE = 4; // places in each bar of a bet
const MAP = { columns: 230, rows: 150 }; // points of the picture of the wave

export const VIEWS = [["copenhagen", "Copenhagen"], ["many-worlds", "Many worlds"], ["pilot-wave", "Pilot wave"], ["qbism", "QBism"]];

/** How many particles go in a pass, from 0 on: as many as asked for, or one at a time at first and then more and more. */
export const fired = (pass, rate) => (rate === "more" ? Math.min(400, pass < 3 ? 1 : Math.round(1.7 ** (pass - 2))) : Number(rate));

/** Where the tally for n stretches starts, in the one list that has them all. */
const from = (n) => ((n - CUTS.least) * (n + CUTS.least - 1)) / 2;

export class Stories {
  t = 0;
  end = Infinity;
  constructor(params, { random = Math.random } = {}) {
    this.random = random;
    this.rate = params.rate;
    this.keep = Math.round(params.paths);
    this.wave = new SlitWave(params);
    const { starts, lands, end } = this.wave;
    // Particles that miss the screen are left out, in all four stories alike.
    this.within = [lands.below(-REACH), lands.below(REACH)];
    const chance = this.within[1] - this.within[0];
    const y = Float64Array.from({ length: 361 }, (_, i) => REACH * (i / 180 - 1));
    this.curve = { y, p: this.wave.density(y, end).map((v) => v / lands.total / chance) };
    this.share = (a, b) => (lands.below(b) - lands.below(a)) / chance;
    this.starts = starts;
    this.map = picture(this.wave);
    // Two agents in QBism, who do not know the phase between the slits. One has no idea of it, the other begins fairly sure of a dark middle.
    this.phases = new Phases(this.wave, REACH);
    this.agents = [prior({}), prior({ sure: params.sure })];
    this.places = this.phases.parts(Float64Array.from({ length: BINS * FINE }, (_, i) => REACH * ((2 * i + 1) / (BINS * FINE) - 1)));
    this.clear();
  }
  /** What is known of a particle before it flies, all of it from one random number: see `draw`. */
  #next() {
    const { random, within: [a, b], wave } = this;
    const u = a + (b - a) * random();
    // Born's rule: the place with a share u of the chance below it. This is the dot, in all four stories.
    return { u, y: wave.lands.place(u), across: random() };
  }
  /** Its path in the pilot wave. The start has the same share u of |ψ|² below it at the slits; where it ends is up to the guiding equation. */
  #path(one) {
    if (!one.path) {
      one.path = this.wave.path(this.starts.place(one.u));
      const off = Math.abs(one.path.at(-1)[1] - one.y);
      this.checked++;
      this.off = Math.max(this.off, off);
      one.met = off < NEAR;
      if (one.met) this.met++;
      if (this.wave.centres.length === 2 && one.path.some(([, y]) => y * one.path[0][1] < 0)) this.crossed++;
    }
    return one.path;
  }
  clear() {
    this.t = 0;
    this.pass = -1;
    this.hits = 0;
    this.dots = new Float32Array(2 * ROOM); // the newest, in a ring: place along the screen, and across it from 0 to 1, which means nothing
    this.bins = new Array(BINS).fill(0);
    this.paths = [];
    this.trail = []; // the last particles that landed
    this.moved = new Set(); // those that were put in another branch by hand
    this.all = []; // of all dots, in their order
    this.tally = new Int32Array(from(CUTS.most + 1)); // how many dots each stretch has, for every number of stretches
    [this.checked, this.met, this.off, this.crossed] = [0, 0, 0, 0];
    this.phases.clear();
    this.#begin();
  }
  /** The bets of both agents as bars, a chance per length for each stretch of the screen: after the dots of the last pass, going over to now. */
  #bets(going) {
    const { phases, agents, told, places } = this;
    const bars = (three) => {
      const p = phases.chances(three, places);
      return Float64Array.from({ length: BINS }, (_, i) => p.subarray(i * FINE, (i + 1) * FINE).reduce((s, v) => s + v / FINE, 0));
    };
    const now = agents.map((first) => phases.bets(first));
    const shown = agents.map((first, i) => {
      const old = going < 1 ? phases.bets(first, told) : now[i];
      return bars(old.map((v, n) => v + (now[i][n] - v) * going));
    });
    const [a, b] = now.map(bars);
    return { shown, most: phases.most, apart: a.reduce((s, v, i) => s + (Math.abs(v - b[i]) * REACH) / BINS, 0) };
  }
  #begin() {
    this.pass++;
    this.batch = Array.from({ length: fired(this.pass, this.rate) }, () => this.#next());
    this.landed = 0;
    this.told = this.phases.told.slice();
    this.#path(this.batch[0]);
  }
  /** When the i-th particle of a pass lands. */
  #when(i) {
    return PASS.land + ((PASS.last - PASS.land) * i) / this.batch.length;
  }
  #land(to) {
    for (; this.landed < this.batch.length && this.#when(this.landed) <= to; this.landed++) {
      const one = this.batch[this.landed];
      one.index = this.hits;
      this.#put(one);
      if (this.paths.length < this.keep) this.paths.push(this.#path(one));
      this.phases.see(one.y);
      this.trail = [...this.trail, one].slice(-TREE.more - 2);
      this.hits++;
    }
  }
  /** A dot goes on the screen, or, with −1, off it. */
  #put(one, sign = 1) {
    if (sign > 0) {
      this.dots.set([one.y, one.across], 2 * (one.index % ROOM));
      this.all[one.index] = one.y;
    }
    this.bins[stretch(one.y, REACH, BINS)] += sign;
    for (let n = CUTS.least; n <= CUTS.most; n++) this.tally[from(n) + stretch(one.y, REACH, n)] += sign;
  }
  /**
   * Another branch at a dot: the one `back` dots ago lands in the stretch `to` of n. It keeps its rank among the dots that could have been in its
   * stretch. The dots after it stay, since how one particle lands says nothing of the next.
   */
  turn(back, to, n) {
    const one = this.trail.at(-1 - back);
    if (!one || !(to >= 0 && to < n)) return;
    const { lands } = this.wave;
    const edge = (i) => lands.below(REACH * ((2 * i) / n - 1));
    const own = stretch(one.y, REACH, n);
    if (own === to) return;
    const rank = Math.min(Math.max((one.u - edge(own)) / (edge(own + 1) - edge(own)), 0.001), 0.999) || 0.5;
    this.#move(one, edge(to) + rank * (edge(to + 1) - edge(to)));
    this.#learn();
  }
  /** Back to the dots that were drawn. */
  restore() {
    for (const one of this.moved) this.#move(one, one.drawn);
    this.#learn();
  }
  #move(one, u) {
    this.#put(one, -1);
    one.drawn ??= one.u;
    one.u = u;
    one.y = this.wave.lands.place(u);
    this.moved[u === one.drawn ? "delete" : "add"](one);
    // In the ring there may be a later dot by now.
    if (one.index >= this.hits - ROOM) this.#put(one);
    else {
      const kept = this.dots.slice();
      this.#put(one);
      this.dots = kept;
    }
    if (!one.path) return;
    // With another end it had another start, and another path from there.
    this.checked--;
    if (one.met) this.met--;
    one.path = null;
    const path = this.#path(one);
    if (one.index < this.paths.length) this.paths[one.index] = path;
  }
  /** The agents go through all the dots again. */
  #learn() {
    this.phases.clear();
    this.all.forEach((y, i) => {
      if (i === this.hits - this.landed) this.told = this.phases.told.slice();
      this.phases.see(y);
    });
  }
  advance(by) {
    this.t += by;
    const whole = Math.floor(this.t + 1e-9);
    while (this.pass < whole) {
      this.#land(1);
      this.#begin();
    }
    this.#land(Math.max(this.t - whole, 0) + 1e-9);
  }
  set(now, changed) {
    if (!changed.every((k) => k === "rate" || k === "sure")) return false;
    this.rate = now.rate; // from the next pass on
    this.agents[1] = prior({ sure: now.sure }); // as if it had been so from the start: the dots say the same
    return true;
  }
  frame() {
    const { wave, batch, hits, curve, map, share } = this;
    const [{ path, y }] = batch; // the one that is followed
    const phase = Math.min(Math.max(this.t - this.pass, 0), 1);
    const [newest, apart] = [this.trail.at(-1), (PASS.last - PASS.land) / batch.length];
    const grown = this.landed && apart > 0.02 ? Math.min((phase - this.#when(this.landed - 1)) / Math.min(0.16, 0.9 * apart), 1) : 1;
    return {
      pass: this.pass, phase, hits, across: batch[0].across, last: this.landed ? batch[this.landed - 1].y : null, now: { path, y }, landed: this.landed > 0,
      dots: this.dots.slice(0, 2 * Math.min(hits, ROOM)), bins: this.bins.slice(), curve, map, paths: this.paths.slice(),
      trail: this.trail.map((one) => one.y), grown: Math.max(grown, 0), newest: newest && [newest.y, newest.across], tally: this.tally.slice(), moved: this.moved.size,
      // The chance of each stretch of the screen, for branches as many as anyone likes: from place to place, 240 steps.
      sums: this.sums ??= Float64Array.from({ length: 241 }, (_, i) => share(-REACH, REACH * (i / 120 - 1))),
      slits: wave.slits, fringe: wave.fringe, distance: wave.distance, end: wave.end, k: wave.k,
      bets: this.#bets(this.landed ? Math.min((phase - PASS.land) / 0.16, 1) : 1),
      checked: this.checked, met: this.met, off: this.off, crossed: this.crossed,
    };
  }
}

/** ψ between the slits and the screen, for a steady beam, at the places of a picture: its phase and its size, 1 at the brightest place of each column. */
function picture(wave) {
  const { columns, rows } = MAP;
  const y = Float64Array.from({ length: rows }, (_, j) => REACH * (1 - (2 * j + 1) / rows));
  const re = new Float32Array(columns * rows);
  const im = new Float32Array(columns * rows);
  const long = BEFORE + wave.distance;
  for (let i = 0; i < columns; i++) {
    const x = ((i + 0.5) / columns) * long - BEFORE;
    // In front of the slits a plane wave comes in.
    const psi = x < 0 ? { re: new Float64Array(rows).fill(0.55), im: new Float64Array(rows) } : wave.psi(y, x / wave.k);
    let most = x < 0 ? 1 : 0;
    if (x >= 0) for (let j = 0; j < rows; j++) most = Math.max(most, Math.hypot(psi.re[j], psi.im[j]));
    const [c, s] = [Math.cos(wave.k * x) / most, Math.sin(wave.k * x) / most];
    for (let j = 0; j < rows; j++) {
      re[j * columns + i] = psi.re[j] * c - psi.im[j] * s;
      im[j * columns + i] = psi.re[j] * s + psi.im[j] * c;
    }
  }
  return { columns, rows, re, im };
}

const SAYS = {
  copenhagen: ["A wave of chances is on its way.", "The chances have become one result."],
  "many-worlds": ["One wave, and nothing besides.", "Every result, each in its own branch.", "Press the end of a branch to follow that one."],
  "pilot-wave": ["The wave steers a particle.", "It lands where its start has led it."],
  qbism: ["No wave out there, only what each agent bets.", "Both see the dot, and each updates their own bets."],
};
const STORIES = {
  all: "Each particle lands once, and its dot is in all four pictures. They differ in what was there before the dot, and in what the dot means.",
  copenhagen: "Between the slits and the screen there is a wave of chances, and asking for a path makes no sense. When the screen registers the particle there is one result, and nothing decided which. Textbooks say that the wave collapses. For Bohr it was a symbol to work out chances with, so nothing had to.",
  "many-worlds": "The wave is all there is, and it never collapses. When it meets the screen, every place where the particle could land gets a branch of its own, with its own dot and someone who sees it. These dots are those of one branch, and a thicker line is a branch with more weight. Press the end of any other to follow it: its dot is then on all four screens. No branch is ruled out. But the odd ones weigh little, and the more dots, the less.",
  "pilot-wave": "The particle is always somewhere. It goes through one slit while its wave goes through both, and the wave steers it round the dark bands. Nobody can know more of the start than |ψ|² tells, so the end comes as a surprise. Starts spread as |ψ|² end up spread as |ψ|², which gives the same dots.",
  qbism: "The wave is not in the room. It is in what an agent expects, so two agents can have two. The bars are their bets on the next dot. Alice began with no idea of the phase between the slits, and Bob fairly sure that the middle is dark. They see the same dots, each updates by the same rule, and the bets draw together. Neither was wrong to begin where they did.",
};
const ALIKE = "The wave is not in the room. It is in what an agent expects, and the bars are the bets of two of them on the next dot. With one slit open there is no phase to be unsure of, so Alice and Bob bet alike. Open both, and they differ.";

/** A share in words, and a number that may be far too small for a computer, from its logarithm. */
const percent = (v) => (v >= 0.0995 ? `${Math.round(100 * v)}%` : v >= 0.001 ? `${(100 * v).toFixed(1)}%` : v > 0 ? "<0.1%" : "0%");
const tiny = (log) => {
  const [m, e] = small(log);
  return e === undefined ? m : `${m} × 10${String(e).replace(/[-\d]/g, (d) => (d === "-" ? "⁻" : "⁰¹²³⁴⁵⁶⁷⁸⁹"[d]))}`;
};
/** The same in two parts, the number and its power of ten if it has one. */
const small = (log) => {
  if (log > -2) return [percent(10 ** log)];
  let e = Math.floor(log);
  let m = (10 ** (log - e)).toFixed(1);
  if (m === "10.0") [m, e] = ["1.0", e + 1];
  return [m, e];
};
const weighed = ({ dots: N, log10, born, even }) => N ? [
  ["Many worlds: weight of this branch", tiny(log10)],
  ["Branches within 10 points of Born's rule: their weight", percent(within(pile(N, born), N, born, 0.1))],
  ["The same branches, counted one each", percent(within(pile(N, even), N, born, 0.1))],
] : [["Many worlds: weight of this branch", "100%, it is the only one"]];

export default define({
  name: "interpretations",
  title: "Interpretations",
  line: "One double slit told in four ways, and all four give the same dots.",
  shape: "full",
  thumb: { from: 6.2, to: 12.2, seconds: 8, width: 620 },
  params: {
    show: choice("Show", [["all", "All four"], ...VIEWS], "all", { look: true }),
    rate: choice("Particles in each pass", [["more", "One, then more and more"], ["1", "1"], ["10", "10"], ["100", "100"], ["1000", "1,000"]], "more"),
    open: choice("Slits open", [["both", "Both"], ["upper", "Upper"], ["lower", "Lower"]], "both"),
    separation: range("Slit separation", [4, 10, 0.25], 7, { of: "length", text: (v) => v.toFixed(2) }),
    width: range("Slit width", [1, 3, 0.1], 1.4, { of: "length", text: (v) => v.toFixed(1) }),
    wave: range("Wavelength", [0.6, 1.6, 0.05], 1.1, { of: "length", text: (v) => v.toFixed(2) }),
    paths: range("Paths kept in the pilot wave", [0, 400, 10], 120, { advanced: true, whole: true, text: String, note: "Those of the first particles since the start. Each is worked out from the wave when its particle lands." }),
    branches: range("Branches drawn in many worlds", [CUTS.least, CUTS.most, 1], 9, { advanced: true, whole: true, look: true, text: String, note: "Into how many parts the picture cuts the screen. That is a choice for the eye: the theory gives every part its weight, but no number of worlds. See what it does to the branches counted one each." }),
    sure: range("How sure Bob is at first, in QBism", [0, 12, 0.5], 6, { advanced: true, text: (v) => v.toFixed(1), note: "That the middle is dark. At 0 Bob would have no more of an idea than Alice, and at 12 it takes some 40 dots until the two agree." }),
  },
  units: ANY,
  clock: { unit: "passes", step: 0.05, pace: () => 0.22 },
  still: 9.45,
  simulate: (p, { random }) => new Stories(p, { random }),
  readings: ({ hits, fringe, off, crossed, checked }) => ({ hits, fringe, pathsChecked: checked, farthestOff: off, crossed }),
  again: { label: "Clear the screen", act: "clear", play: false },
  buttons: [{ label: "Back to the first branch", act: "restore", when: ({ show }) => show === "many-worlds", off: ({ moved }) => !moved }],
  sound: {
    says: "One drop for each dot, and only one, though four pictures show it. Its pitch is where on the screen the dot lands: low at the bottom, high at the top.",
    hear: ({ frame, t }, was) => {
      const before = was.frame.hits;
      const fresh = Math.min(Math.max(frame.hits - before, 0), 12);
      return Array.from({ length: fresh }, (_, i) => {
        const at = frame.dots[2 * ((frame.hits - fresh + i) % ROOM)] / REACH;
        return { body: "tick", pitch: 700 * 2 ** (1.4 * at), seconds: 0.09, loud: 0.22, t: was.t + ((t - was.t) * (i + 0.5)) / fresh };
      });
    },
  },
  pictures: {
    stage: canvas(draw, {
      hint: "Press a picture to see it alone.",
      label: "The same double slit in four pictures: Copenhagen, many worlds, pilot wave and QBism. The dots on the four screens are the same dots. A press on a picture shows it alone. In many worlds alone, the arrows up and down follow the next branch at the newest dot.",
      hand: {
        down: (p, { keep }) => {
          keep.press = [p.x, p.y];
          return "loose";
        },
        up: (p, state, view) => {
          const { press } = state.keep;
          state.keep.press = null;
          if (!press || Math.hypot(p.x - press[0], p.y - press[1]) > 10) return;
          const { ends } = state.keep;
          if (state.params.show === "many-worlds" && ends?.length) {
            const far = (it) => Math.hypot(p.x - it.x, p.y - it.y);
            const it = ends.reduce((a, b) => (far(b) < far(a) ? b : a));
            if (far(it) < 22) return void view.act("turn", it.back, it.to, state.params.branches);
          }
          if (state.params.show !== "all") return void view.set({ show: "all" });
          const found = layout(state).panels.find(({ x, y, w, h }) => p.x >= x && p.x <= x + w && p.y >= y && p.y <= y + h);
          if (found) view.set({ show: found.view });
        },
        key: (name, { params: { show, branches: n }, frame }, view) => {
          const by = { ArrowUp: 1, ArrowDown: -1 }[name];
          if (!by || show !== "many-worlds" || !frame?.newest) return false;
          view.act("turn", 0, stretch(frame.newest[0], REACH, n) + by, n);
        },
        cancel: (p, { keep }) => void (keep.press = null),
      },
    }),
    chart: canvas(chart, { label: "The dots counted along the screen, with the chance they are drawn from as a line" }),
  },
  words: [STORY, "Nothing measured here can tell the four apart. Each has |ψ|² for the dots, and gets there by its own road."],
  tell: ({ hits, fringe, met, crossed, checked, bets, sums, tally }, { show, open, branches: n }, say) => ({
    story: show === "qbism" && open !== "both" ? ALIKE : STORIES[show],
    figure: [count(hits), `${hits === 1 ? "dot" : "dots"}, the same in all four`],
    key: "Bars count the dots along the screen. The line is |ψ|², the chance that they are drawn from.",
    rows: [
      ["Fringe spacing, $\\lambda L/d$", open === "both" ? say(fringe, "length") : "one slit, no fringes"],
      ["Pilot wave: paths that end on their dot", `${count(met)} of ${count(checked)}`],
      ...(open === "both" ? [["Pilot wave: paths that cross the middle", crossed ? String(crossed) : "none"]] : []),
      ...(show === "many-worlds" ? weighed(branch(weigh(sums, n), tally.subarray(from(n), from(n + 1)))) : []),
      ["QBism: the two agents' bets differ by", open === "both" ? `${(100 * bets.apart).toFixed(bets.apart < 0.0995 ? 1 : 0)}%` : "nothing, with one slit"],
    ],
  }),
  notes: [
    ["Why the dots are the same", "Each particle gets one random number $u$ from 0 to 1. Its dot is the place on the screen with a share $u$ of |ψ|² below it, which is Born's rule. That one list of dots is in all four pictures. In three of them $u$ stands for nothing that was there before. In the pilot wave it is the start: the place at the slits with a share $u$ of |ψ|² below it. The path from there comes from the guiding equation alone, and it ends on the dot, to three decimals or better."],
    ["Copenhagen", "This is a family of views and not one doctrine. Bohr took the wave as a symbol, so for him there was no real wave to collapse. Heisenberg did speak of a collapse, and von Neumann wrote it down as a rule. So the wave that goes out in the picture can be read as an event or as the end of a calculation. What the views share is that the experiment as a whole gives one result, and chances are all that can be said ahead of it."],
    ["Many worlds", "After Everett. Branches come from decoherence: the screen and all around it take up a record of where the particle is, and the records no longer interfere. That happens gradually and has no sharp grain, so nobody can count the worlds. The picture cuts the screen into as many parts as you like, and only the weight of each part means something. Why weights should act as chances for whoever lives in a branch is argued over: there are derivations of Born's rule, by Deutsch and Wallace among others, and there are critics. The tree follows the last dots, along the branch that has them on its screen."],
    ["Born's rule, branch by branch", "Show many worlds alone. The weight of a branch is the product of the |ψ|² of the places where its dots are, so it shrinks with every dot, for every branch. What tells is all of them together. The marked stretches of the screen have more than their even share of |ψ|². After $N$ dots, the branches with $k$ dots there weigh $C(N, k) p^k(1 - p)^{N-k}$ together, where $p$ is the |ψ|² of the marked stretches. That piles up at $k/N = p$, which is Born's rule, and gets narrower as $1/\\sqrt{N}$. The branches where the rule looks wrong are all still there, and their weight goes to 0. Now count the branches, one each. They pile up at the share of stretches that are marked, whatever |ψ|² is, and move when the screen is cut in another way. No experiment finds that. So the picture shows what the weights do, but not why a weight should be a chance: |ψ|² was put in at the start. One answer is about not knowing where you are. The dot has landed and you haven't looked, so you are in one of the branches and can't say which. The numbers at the ends are then your chances of each, if weight is what counts, and a look leaves one of them. Whether that if can be derived is what the argument is about."],
    ["Pilot wave", "After de Broglie and Bohm. The velocity is $v = (\\hbar/m) \\mathrm{Im}(\\psi'/\\psi)$, with the ψ of the other pictures. Paths of one particle never meet, because each place has one velocity. The two halves of this experiment mirror each other, so no path crosses the middle, and a dot in the upper half came through the upper slit. The dots match if the starts are spread as |ψ|², which the theory takes as its equilibrium. The wave is not used up. For several entangled particles the velocity of each depends at once on where the others are, so the theory is openly nonlocal, as Bell's theorem demands of any theory of its kind."],
    ["QBism", "After Fuchs, Mermin and Schack. A quantum state belongs to the agent who uses it and holds what that agent expects from their own actions. So the wave is in what the agents bet, and none is drawn between slits and screen. Born's rule is advice on how bets have to fit together. A friend who has not looked yet rightly keeps the old bets, and neither of the two is wrong."],
    ["Alice's bets and Bob's", "Both know the slits, and neither is certain of the phase φ between the waves from the two. Alice gives every phase the same weight. Bob's weights go as $\\exp(\\kappa \\cos(\\varphi - \\pi))$, which expects a dark middle. A dot at $y$ multiplies the weight of each phase by the chance that this phase gives to $y$. That is Bayes's rule, and it is the same for both. So the dots draw the bets together, because neither of the two had ruled a phase out: whoever gives a phase no weight at all never comes round to it. Someone sure of $\\varphi = 0$ bets |ψ|² from the first dot on and has nothing to learn. In many worlds or with a pilot wave, all this would be ignorance of a wave that is there. For a QBist the bets are all there is to the state, and no better one stands behind them. With one slit open there is no phase to be unsure of, and both bet alike."],
    ["Can an experiment decide?", "Not this one. The four agree on every number here, as long as the starts in the pilot wave are spread as |ψ|². Average paths like these were measured with single photons in 2011 (Kocsis and others, Science 332, 1170). All four views predict that result too, so it is no evidence for one of them. Theories in which the wave really collapses, by a law of its own, are something else: they change the numbers, and experiments look for that."],
    ["What it assumes", "One particle without spin, in natural units with $\\hbar = m = 1$. It flies to the screen at a steady speed, so the distance from the slits stands for the time, and only the spread along the screen is worked out, exactly. The slits have soft edges: 95% of what one lets through is within its width. Particles that miss the screen are left out. The wave comes past as a train, so that it can be seen to move, and each distance has its brightest place equally bright. Hue is phase. How far across the screen a dot stands means nothing."],
  ],
});

/** Where things go: the four panels, or the one that is shown. */
function layout({ w, h, room, params }) {
  const gutter = w < 620 ? 12 : Math.min(40, 0.035 * w);
  const head = w < 620 ? 40 : 58;
  const bottom = h - 10 - (room ? room + 4 : 0);
  // On a phone one under the other, unless that would leave them too low to read.
  const stacked = w < 1.15 * (bottom - head) && bottom - head > 400;
  const shown = params.show === "all" ? VIEWS : VIEWS.filter(([id]) => id === params.show);
  const columns = shown.length === 1 || stacked ? 1 : 2;
  const rows = shown.length / columns;
  const gap = [columns === 2 ? Math.min(44, Math.max(14, 0.045 * w)) : 0, stacked ? 8 : 16];
  // Many worlds alone has room below for all branches together.
  const alone = shown.length === 1 && shown[0][0] === "many-worlds" && bottom - head > 250;
  const below = alone ? Math.min(Math.max(0.4 * (bottom - head), Math.min(w <= 700 ? 176 : 130, 0.55 * (bottom - head))), 260) : 0;
  const [wide, tall] = [(w - 2 * gutter - gap[0] * (columns - 1)) / columns, (bottom - head - below - gap[1] * (rows - 1)) / rows];
  return {
    gutter, head, below: alone && [gutter, bottom - below + 16, w - 2 * gutter, below - 16],
    panels: shown.map(([view, title], i) => ({ view, title, x: gutter + (i % columns) * (wide + gap[0]), y: head + Math.floor(i / columns) * (tall + gap[1]), w: wide, h: tall })),
  };
}

function draw(c, state) {
  const { frame, theme, w } = state;
  const { gutter, head, panels, below } = layout(state);
  const small = w < 620;
  const { hits } = frame;
  // What it is all about, in large letters.
  const words = hits === 0 ? "Four stories of one experiment" : hits === 1 ? "Four stories, the same dot" : `Four stories, the same ${count(hits)} dots`;
  c.font = `${small ? 21 : 30}px ${SERIF}`;
  c.fillStyle = theme.strong;
  c.textAlign = "center";
  c.fillText(words, w / 2, small ? 26 : 38, w - 2 * gutter);
  c.textAlign = "left";
  state.keep.ends = [];
  for (const panel of panels) story(c, state, panel, Boolean(below));
  if (below) together(c, state, below);
}

/** One of the four: the flight from the slits, the screen, and to its right what this story says about the chances. */
function story(c, { frame, params, theme, keep, still }, { view, title, x, y, w, h }, alone) {
  const { landed, phase, distance, slits, curve } = frame;
  const title_ = 15;
  const top = y + title_ + 7;
  const tall = h - title_ - 7;
  const strip = Math.min(Math.max(0.1 * w, 30), 64);
  const aside = alone ? 0.5 * w : Math.min(0.29 * w, 260);
  const field = { x, w: w - strip - aside };
  const screen = x + field.w;
  const px = (v) => x + ((v + BEFORE) / (distance + BEFORE)) * field.w;
  const py = (v) => top + ((REACH - v) / (2 * REACH)) * tall;

  c.font = `600 ${title_}px ${SANS}`;
  c.fillStyle = theme.strong;
  c.textBaseline = "alphabetic";
  c.fillText(title, x, y + 11);
  const named = c.measureText(title).width;
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  const apart = named * (still ? 1.2 : 1) + 12; // a still only guesses how wide words are
  const two = view === "qbism" && !landed && params.sure > 0 && slits.length === 2;
  const says = [...(two ? ["Alice began with no idea of the phase, Bob with a dark middle."] : []), ...(alone && frame.hits ? [SAYS[view][2]] : []), SAYS[view][landed ? 1 : 0]];
  const fits = says.find((words) => apart + c.measureText(words).width * (still ? 1.1 : 1) <= w);
  if (fits) c.fillText(fits, x + apart, y + 11);

  const front = -BEFORE - 2 * LENGTH + (phase / PASS.land) * (distance + BEFORE + 2 * LENGTH); // where the middle of the wave train is
  // In QBism there is no wave in the room. In Copenhagen it is gone with the result. In the other two it goes on.
  if (view !== "qbism" && !(view === "copenhagen" && landed)) train(c, { frame, theme, keep: (keep.train ??= {}), front }, [x, top, field.w, tall]);

  // The paths so far, then the one that is under way.
  if (view === "pilot-wave") {
    const at = ([t, v]) => [px((t / frame.end) * distance), py(v)];
    const faint = Math.min(0.75, Math.max(0.3, 6 / Math.sqrt(frame.paths.length + 1)));
    for (const path of frame.paths) polyline(c, path.map(at), theme.veil(0.8 * faint), field.w < 260 ? 0.65 : 0.9);
    const gone = landed ? frame.now.path : [];
    if (landed) polyline(c, gone.map(at), theme.strong, 1.8);
    else if (front > 0) {
      const t = (front / distance) * frame.end;
      const i = frame.now.path.findIndex((p) => p[0] >= t);
      const [a, b] = [frame.now.path[Math.max(i - 1, 0)], frame.now.path[Math.max(i, 0)]];
      const s = b[0] > a[0] ? (t - a[0]) / (b[0] - a[0]) : 0;
      const here = [t, a[1] + (b[1] - a[1]) * s];
      polyline(c, [...frame.now.path.slice(0, Math.max(i, 1)), here].map(at), theme.strong, 1.8);
      disc(c, ...at(here), 4.5, theme.strong, theme.paper, 1.5);
    }
  }

  // The wall with its slits.
  let from = -REACH;
  c.fillStyle = theme.bar;
  for (const [lo, hi] of [...slits, [REACH, REACH]]) {
    c.fillRect(px(0) - 2, py(lo), 4, py(from) - py(lo));
    from = hi;
  }

  // The screen, seen from the front. The dots are the same in every panel: this is one list, drawn by one line of code.
  c.fillStyle = theme.well;
  c.fillRect(screen, top, strip, tall);
  if (alone) {
    const { bright } = known(frame, params);
    c.fillStyle = theme.veil(0.13);
    bright.forEach((lit, i) => lit && c.fillRect(screen, top + tall * (1 - (i + 1) / bright.length), strip, tall / bright.length));
  }
  polyline(c, [[screen, top], [screen, top + tall]], theme.rule, 1.5);
  const { dots } = frame;
  const size = Math.max(1.1, Math.min(3.2, 2.2 * Math.sqrt((strip * tall) / 9000) * (dots.length > 1200 ? 0.75 : 1)));
  c.fillStyle = theme.grain;
  const [first, room] = [still ? Math.max(0, dots.length - 2 * 900) : 0, strip - 6];
  for (let i = first; i < dots.length; i += 2) c.fillRect(screen + 3 + dots[i + 1] * room - size / 2, py(dots[i]) - size / 2, size, size);
  // The newest one, for a moment.
  if (landed) {
    const [spot, across, s] = view === "many-worlds" ? [...frame.newest, frame.grown] : [frame.now.y, frame.across, Math.min((phase - PASS.land) / 0.12, 1)];
    const at = [screen + 3 + across * room, py(spot)];
    if (s < 1) disc(c, ...at, 4 + 12 * s, null, theme.veil(1 - s), 2);
    disc(c, ...at, 3.2, theme.strong);
  }

  const side = [screen + strip, top, aside, tall];
  if (view === "many-worlds") tree(c, { frame, params, theme, py, ends: keep.ends, alone }, side);
  else if (view === "pilot-wave") ends(c, { frame, theme, py }, side);
  else if (view === "qbism") agents(c, { frame, theme, py, wall: px(0) + 2 }, { left: screen, right: screen + strip, wide: aside, top, tall });
  else chances(c, { curve, theme, py, frame }, side);
}

/** The wave between the slits and the screen, as a train on its way. It is the same picture in every panel that has it. */
function train(c, { frame, theme, keep, front }, at) {
  const { map: { columns, rows, re, im }, distance, k } = frame;
  const { light, ground } = theme;
  const t = front / k;
  const [cos, sin] = [Math.cos((k * k * t) / 2), -Math.sin((k * k * t) / 2)];
  const long = BEFORE + distance;
  const sizes = Float32Array.from({ length: columns }, (_, i) => {
    const x = ((i + 0.5) / columns) * long - BEFORE;
    return Math.exp(-((x - front) ** 2) / (4 * LENGTH ** 2)) * (x < 0 ? 0.6 : 1);
  });
  pixels(c, {
    width: columns, height: rows, at, keep, key: `${frame.pass} ${front} ${theme.name} ${k} ${distance} ${frame.slits}`,
    fill: (out) => {
      for (let j = 0, q = 0, p = 0; j < rows; j++) {
        for (let i = 0; i < columns; i++, q++, p += 4) {
          const glow = Math.min(1.15 * sizes[i] * Math.hypot(re[q], im[q]), 1);
          const rgb = glow > 0.004 ? phaseColour(re[q] * cos - im[q] * sin, re[q] * sin + im[q] * cos) : [0, 0, 0];
          for (let n = 0; n < 3; n++) {
            const lit = ground[n] - glow * (ground[n] - rgb[n] * (light ? 0.8 : 1));
            out[p + n] = 255 * (lit <= 0.0031308 ? 12.92 * lit : 1.055 * Math.min(lit, 1) ** (1 / 2.4) - 0.055);
          }
          out[p + 3] = 255;
        }
      }
    },
  });
}

/** The curve of chances beside the screen. With a result it is all at one place. */
function chances(c, { curve, theme, py, frame: { landed, now } }, [x, , w]) {
  const [left, wide] = [x + 4, w - 10];
  if (landed) polyline(c, [[left, py(now.y)], [left + wide, py(now.y)]], theme.strong, 3);
  else hump(c, curve, theme, py, [left, wide], true);
}
/** Alice and Bob on the two sides of the screen, each with their bets on the next dot in their head. */
function agents(c, { frame: { bets, landed, phase, now }, theme, py, wall }, { left, right, wide, top, tall }) {
  const head = Math.min(26, 0.24 * wide);
  const r = Math.min(head * 0.36, 8.5);
  const step = (2 * REACH) / BINS;
  const long = wide - head - 18;
  const fresh = landed ? Math.max(1 - (phase - PASS.land) / 0.2, 0) : 0;
  ["Alice", "Bob"].forEach((name, i) => {
    const way = i ? 1 : -1; // to the right of the screen, or to the left
    const x = i ? right : left;
    const at = (v) => x + way * v;
    bubble(c, [Math.min(at(4), at(wide - head - 2)), top + 1, wide - head - 6, tall - 2], theme);
    const [hx, hy] = [at(wide - 1.5 * r), top + tall - 2.8 * r];
    disc(c, hx - way * 2.1 * r, hy - 1.7 * r, r * 0.34, theme.soft);
    disc(c, hx - way * 1.2 * r, hy - 1.5 * r, r * 0.22, theme.soft);
    disc(c, hx, hy, r, theme.ink);
    c.beginPath();
    c.arc(hx, top + tall, 1.5 * r, Math.PI, 2 * Math.PI);
    c.closePath();
    c.fillStyle = theme.ink;
    c.fill();
    c.fillStyle = theme.veil(0.7);
    bets.shown[i].forEach((p, n) => {
      const [a, b] = [py((n + 1) * step - REACH), py(n * step - REACH)];
      const size = (p / bets.most) * long;
      c.fillRect(Math.min(at(8), at(8 + size)), a + 0.3, size, Math.max(b - a - 0.6, 0.6));
    });
    // The dot is seen by both.
    if (fresh) polyline(c, [[at(8), py(now.y)], [at(8 + long), py(now.y)]], theme.veil(fresh), 2);
    c.font = `600 ${wide < 90 ? 10 : 12}px ${SANS}`;
    c.fillStyle = theme.ink;
    c.textAlign = i ? "right" : "left";
    c.fillText(name, at(wide - head - 10), top + (wide < 90 ? 13 : 18));
  });
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "center";
  const free = left - wide - wall;
  const lines = free > 270 ? ["No wave is drawn here.", "It is in what Alice and Bob expect."] : free > 125 && tall > 60 ? ["No wave here.", "It is in what", "the two expect."] : free > 64 ? ["No wave", "here."] : [];
  lines.forEach((line, i) => c.fillText(line, wall + free / 2, top + tall / 2 + 17 * (i - (lines.length - 1) / 2) + 4));
  c.textAlign = "left";
}
function hump(c, { y, p }, theme, py, [left, wide], filled) {
  const most = Math.max(...p);
  const line = Array.from(y, (v, i) => [left + (p[i] / most) * wide, py(v)]);
  if (filled) {
    c.beginPath();
    [[left, line[0][1]], ...line, [left, line.at(-1)[1]]].forEach(([a, b], i) => c[i ? "lineTo" : "moveTo"](a, b));
    c.fillStyle = theme.veil(0.16);
    c.fill();
  }
  polyline(c, line, theme.strong, 1.6);
}
function bubble(c, [x, y, w, h], theme) {
  const r = Math.min(12, w / 4);
  const quarter = Math.PI / 2;
  c.beginPath();
  c.arc(x + w - r, y + r, r, -quarter, 0);
  c.arc(x + w - r, y + h - r, r, 0, quarter);
  c.arc(x + r, y + h - r, r, quarter, 2 * quarter);
  c.arc(x + r, y + r, r, 2 * quarter, 3 * quarter);
  c.closePath();
  c.strokeStyle = theme.rule;
  c.lineWidth = 1.2;
  c.stroke();
}

/** Where the paths have ended, as bars, with |ψ|² as a line. */
function ends(c, { frame, theme, py }, [x, , w]) {
  const { bins, hits, curve } = frame;
  const [left, wide] = [x + 4, w - 10];
  const most = Math.max(...curve.p);
  const step = (2 * REACH) / BINS;
  const enough = hits > 150; // fewer make no shape
  const long = Math.max(most, ...(enough ? bins.map((n) => n / hits / step) : [0]));
  if (enough) {
    c.fillStyle = theme.bar;
    bins.forEach((n, i) => {
      const [a, b] = [py(-REACH + (i + 1) * step), py(-REACH + i * step)];
      c.fillRect(left, a + 0.4, (n / hits / step / long) * wide, Math.max(b - a - 0.8, 0.6));
    });
  }
  hump(c, curve, theme, py, [left, (wide * most) / long], false);
}

/** The stretches of the screen with their weights, and what they say of the branch on show. */
function known({ sums, tally }, { branches: n }) {
  const weights = weigh(sums, n);
  return { weights, ...branch(weights, tally.subarray(from(n), from(n + 1))) };
}

/**
 * Every landing splits the branch it happens in. One fan for each of the last dots, along the branch that has them. That branch ends at the height
 * of its dot, where the next landing splits it. The others end in the middle of their stretch of the screen.
 */
function tree(c, { frame, params, theme, py, ends, alone }, [x, y, w, h]) {
  const { grown } = frame;
  const n = params.branches;
  const { weights } = known(frame, params);
  const columns = alone && w > 330 ? TREE.more : TREE.few;
  const past = frame.trail.slice(-columns - 2);
  const bands = Array.from(weights, (weight, i) => ({ y: REACH * ((2 * i + 1) / n - 1), weight }));
  const heaviest = Math.max(...weights);
  const thick = (b) => 3.4 * (b.weight / heaviest);
  const words = alone && h / n >= 11; // room for the weights at the ends
  const column = (w - (alone ? 48 : 10)) / columns;
  const last = past.length - 1;
  // The newest fan opens at the right edge, and what is older moves off to the left as it opens.
  const right = past.length > columns ? columns + 1 - grown : past.length;
  const at = (i) => x + 3 + (right - (last - i)) * column;
  c.save();
  c.beginPath();
  c.rect(x + 1, y - 2, w, h + 4);
  c.clip();
  c.font = `12px ${SANS}`;
  past.forEach((v, i) => {
    const from = [at(i) - column, py(i ? past[i - 1] : 0)];
    const s = i === last ? grown : 1;
    const own = stretch(v, REACH, n);
    const end = (b) => [from[0] + column * s, from[1] + (py(b.y) - from[1]) * s];
    const line = (b, colour, wide) => {
      const [ex, ey] = end(b);
      polyline(c, [from, [ex, ey]], colour, wide);
      // It splits as well at the next landing, and only the beginning of that is drawn. The newest have their own dot at the end.
      if (i < last && colour !== theme.strong) for (const lean of [-1, 0, 1]) polyline(c, [[ex, ey], [ex + column * 0.24, ey + lean * Math.min(column * 0.13, h / n / 3)]], theme.veil(0.3), Math.max(0.3, wide / 3));
      if (i === last) disc(c, ex, ey, colour === theme.strong ? 3.2 : 1.8, colour);
    };
    bands.forEach((b, j) => {
      const [ex, ey] = end(b);
      if (j !== own) line(b, theme.veil(0.4), Math.max(0.35, thick(b)));
      if (alone && s === 1 && ex > x + 8) ends?.push({ x: ex, y: ey, back: last - i, to: j });
      if (words && i === last && s === 1) {
        c.fillStyle = j === own ? theme.strong : theme.soft;
        c.fillText(percent(b.weight), ex + 8, ey + 4);
      }
    });
    line({ y: v }, theme.strong, Math.max(1.4, thick(bands[own])));
  });
  c.restore();
}

/** All branches after so many dots, by how many of these are in the marked stretches: by weight, and counted one each. And the weight of the one on show. */
function together(c, { frame, params, theme }, [x, y, w, h]) {
  const { dots: N, hits, born, even, log10, weights } = known(frame, params);
  const side = w > 640;
  const [left, wide] = side ? [x + 0.36 * w, 0.64 * w] : [x, w];
  const say = (words, at, down, colour = theme.soft, font = `13px ${SANS}`) => {
    c.font = font;
    c.fillStyle = colour;
    c.fillText(words, at, down);
  };
  // A power of ten is drawn as a smaller number, higher up: a font may have only some of the digits for that. The two parts meet at `joint`.
  const weight = (at, down, size) => {
    const [m, e] = small(log10);
    if (e === undefined) return say(m, at, down, theme.strong, `${size}px ${SERIF}`);
    const joint = c.textAlign === "right" ? at - 0.62 * size * (0.7 + 0.5 * String(-e).length) : at + 3.4 * size;
    c.textAlign = "right";
    say(`${m} × 10`, joint - 1, down, theme.strong, `${size}px ${SERIF}`);
    c.textAlign = "left";
    say(`−${-e}`, joint, down - 0.38 * size, theme.strong, `${0.62 * size}px ${SERIF}`);
  };
  // The weight of this branch, with its last factors.
  const factors = frame.trail.slice(side ? -4 : -3).map((v) => percent(weights[stretch(v, REACH, params.branches)]));
  const product = N ? `${N > factors.length ? "… × " : ""}${factors.join(" × ")}` : "No dot yet, so there is one branch.";
  say("Weight of this branch", x, y + 11, theme.ink, `600 13px ${SANS}`);
  if (side) {
    weight(x, y + 44, 28);
    say(product, x, y + 68);
    if (N) say(`${count(hits)} of its ${count(N)} ${N === 1 ? "dot is" : "dots are"} in the marked stretches.`, x, y + 88);
  } else {
    c.textAlign = "right";
    weight(x + w, y + 13, 18);
    c.textAlign = "left";
    say(product, x, y + 30);
  }
  const top = side ? y : y + 42;
  say(side ? "All branches, by their share of dots in the marked stretches" : "All branches, by share of dots in marked stretches", left, top + 11, theme.ink, `600 13px ${SANS}`);
  const [up, floor] = [top + 36, y + h - 18];
  const px = (share) => left + 6 + share * (wide - 12);
  polyline(c, [[left, floor], [left + wide, floor]], theme.rule, 1);
  const mark = N ? `this branch: ${percent(hits / N)}` : "";
  const here = Math.min(Math.max(px(hits / N), left + 62), left + wide - 62);
  [[0, "left"], [0.5, "center"], [1, "right"]].forEach(([v, align]) => {
    if (mark && Math.abs(px(v) - here) < 100) return;
    c.textAlign = align;
    say(`${100 * v}%`, px(v), floor + 15);
  });
  if (N) {
    const piles = [pile(N, even), pile(N, born)];
    const most = Math.max(...piles.map(({ chances }) => Math.max(...chances)));
    const high = (v) => floor - (v / most) * (floor - up);
    const bar = Math.min((0.8 * (wide - 12)) / N, 26);
    piles.forEach(({ from: first, chances }, i) => {
      if (bar >= 5) {
        chances.forEach((v, k) => {
          const [bx, by] = [px((first + k) / N), high(v)];
          const [a, b] = [Math.max(bx - bar / 2, left), Math.min(bx + bar / 2, left + wide)];
          c.fillStyle = theme.veil(0.5);
          if (i) c.fillRect(a, by, b - a, floor - by);
          else if (floor - by > 0.5) polyline(c, [[a, floor], [a, by], [b, by], [b, floor]], theme.soft, 1.2);
        });
        return;
      }
      const line = Array.from(chances, (v, k) => [px((first + k) / N), high(v)]);
      if (i) {
        c.beginPath();
        [[line[0][0], floor], ...line, [line.at(-1)[0], floor]].forEach(([a, b], k) => c[k ? "lineTo" : "moveTo"](a, b));
        c.fillStyle = theme.veil(0.4);
        c.fill();
      }
      polyline(c, line, i ? theme.strong : theme.soft, i ? 1.6 : 1.3);
    });
    // The two shares that they pile up at, one named on each side.
    const [low, great] = born < even ? [["by weight", born], ["one each", even]] : [["one each", even], ["by weight", born]];
    [[low, "right", -5], [great, "left", 5]].forEach(([[words, v], align, off]) => {
      c.textAlign = align;
      say(`${words}: ${percent(v)}`, px(v) + off, up - 5, words === "by weight" ? theme.strong : theme.soft);
      polyline(c, [[px(v), up - 13], [px(v), up - 3]], words === "by weight" ? theme.strong : theme.soft, 1.2);
    });
    // The branch on show.
    disc(c, px(hits / N), floor, 4.5, theme.strong, theme.paper, 1.5);
    c.textAlign = "center";
    say(mark, here, floor + 18, theme.strong);
  }
  c.textAlign = "left";
}

/** Bars for the dots, and as a line the chance that they are drawn from. */
function chart(c, { frame, theme, w, h }) {
  const { bins, hits, curve } = frame;
  const step = (2 * REACH) / BINS;
  const line = Array.from(curve.y, (v, i) => [((v + REACH) / (2 * REACH)) * w, curve.p[i] * step * Math.max(hits, 1)]);
  const top = 1.06 * Math.max(...bins, ...line.map((p) => p[1]));
  const y = (v) => h - 1 - (v / top) * (h - 4);
  c.fillStyle = theme.rule;
  c.fillRect(0, h - 1, w, 1);
  c.fillStyle = theme.bar;
  bins.forEach((n, i) => c.fillRect((i * w) / BINS + 0.5, y(n), w / BINS - 1, h - 1 - y(n)));
  polyline(c, line.map(([x, v]) => [x, y(v)]), theme.strong, 2);
}
