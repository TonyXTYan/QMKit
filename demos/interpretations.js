// One double slit, told in four ways side by side: Copenhagen, many worlds, pilot wave and QBism. The dots are drawn once, by Born's rule, and
// all four pictures show that one list. What differs is what each says went on before a dot, and what the dot is.

import { phaseColour } from "./kit/colour.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, SERIF, count, disc, pixels, polyline } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";
import { Phases, prior } from "./parts/bets.js";
import { SlitWave } from "./parts/slit-paths.js";

/** Half of the screen, how far the picture goes in front of the slits, and for how many dots there is room on it. */
export const SCREEN = { reach: 12, before: 2.6, room: 2500, bins: 48 };
const { reach: REACH, before: BEFORE, room: ROOM, bins: BINS } = SCREEN;
/** A pass: the particle that is followed lands at `land`, and the others of the same pass one by one until `last`. */
export const PASS = { land: 0.6, last: 0.92 };
const LENGTH = 1.7; // of the wave train that is drawn, as a standard deviation
const NEAR = 1e-3; // how close to its dot a path has to end
const TREE = 4; // landings that the tree of branches goes back
const FINE = 4; // places in each bar of a bet
const MAP = { columns: 230, rows: 150 }; // points of the picture of the wave

export const VIEWS = [["copenhagen", "Copenhagen"], ["many-worlds", "Many worlds"], ["pilot-wave", "Pilot wave"], ["qbism", "QBism"]];

/** How many particles go in a pass, from 0 on: as many as asked for, or one at a time at first and then more and more. */
export const fired = (pass, rate) => (rate === "more" ? Math.min(400, pass < 3 ? 1 : Math.round(1.7 ** (pass - 2))) : Number(rate));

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
      if (off < NEAR) this.met++;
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
    this.tree = []; // the followed particles of the last passes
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
      this.dots.set([one.y, one.across], 2 * (this.hits % ROOM));
      this.bins[Math.min(BINS - 1, Math.floor(((one.y + REACH) / (2 * REACH)) * BINS))]++;
      if (this.paths.length < this.keep) this.paths.push(this.#path(one));
      this.phases.see(one.y);
      if (this.landed === 0) this.tree = [...this.tree, one.y].slice(-TREE - 2);
      this.hits++;
    }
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
    return {
      pass: this.pass, phase, hits, across: batch[0].across, last: this.landed ? batch[this.landed - 1].y : null, now: { path, y }, landed: this.landed > 0,
      dots: this.dots.slice(0, 2 * Math.min(hits, ROOM)), bins: this.bins.slice(), curve, map, paths: this.paths.slice(), tree: this.tree.slice(),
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
  "many-worlds": ["One wave, and nothing besides.", "Every result, each in its own branch."],
  "pilot-wave": ["The wave steers a particle.", "It lands where its start has led it."],
  qbism: ["No wave out there, only what each agent bets.", "Both see the dot, and each updates their own bets."],
};
const STORIES = {
  all: "Each particle lands once, and its dot is in all four pictures. They differ in what was there before the dot, and in what the dot means.",
  copenhagen: "Between the slits and the screen there is a wave of chances, and asking for a path makes no sense. When the screen registers the particle there is one result, and nothing decided which. Textbooks say that the wave collapses. For Bohr it was a symbol to work out chances with, so nothing had to.",
  "many-worlds": "The wave is all there is, and it never collapses. When it meets the screen, every place where the particle could land gets a branch of its own, with its own dot and someone who sees it. These dots are those of one branch. A thicker line is a branch with more weight.",
  "pilot-wave": "The particle is always somewhere. It goes through one slit while its wave goes through both, and the wave steers it round the dark bands. Nobody can know more of the start than |ψ|² tells, so the end comes as a surprise. Starts spread as |ψ|² end up spread as |ψ|², which gives the same dots.",
  qbism: "The wave is not in the room. It is in what an agent expects, so two agents can have two. The bars are their bets on the next dot. Alice began with no idea of the phase between the slits, and Bob fairly sure that the middle is dark. They see the same dots, each updates by the same rule, and the bets draw together. Neither was wrong to begin where they did.",
};
const ALIKE = "The wave is not in the room. It is in what an agent expects, and the bars are the bets of two of them on the next dot. With one slit open there is no phase to be unsure of, so Alice and Bob bet alike. Open both, and they differ.";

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
    separation: range("Slit separation", [4, 10, 0.25], 7, { text: (v) => v.toFixed(2) }),
    width: range("Slit width", [1, 3, 0.1], 1.4, { text: (v) => v.toFixed(1) }),
    wave: range("Wavelength", [0.6, 1.6, 0.05], 1.1, { text: (v) => v.toFixed(2) }),
    paths: range("Paths kept in the pilot wave", [0, 400, 10], 120, { advanced: true, whole: true, text: String, note: "Those of the first particles since the start. Each is worked out from the wave when its particle lands." }),
    branches: range("Branches drawn in many worlds", [3, 25, 1], 9, { advanced: true, whole: true, look: true, text: String, note: "Into how many parts the picture cuts the screen. That is a choice for the eye: the theory gives every part its weight, but no number of worlds." }),
    sure: range("How sure Bob is at first, in QBism", [0, 12, 0.5], 6, { advanced: true, text: (v) => v.toFixed(1), note: "That the middle is dark. At 0 Bob would have no more of an idea than Alice, and at 12 it takes some 40 dots until the two agree." }),
  },
  clock: { unit: "passes", step: 0.05, pace: () => 0.22 },
  still: 9.45,
  simulate: (p, { random }) => new Stories(p, { random }),
  readings: ({ hits, fringe, off, crossed, checked }) => ({ hits, fringe, pathsChecked: checked, farthestOff: off, crossed }),
  again: { label: "Clear the screen", act: "clear", play: false },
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
      label: "The same double slit in four pictures: Copenhagen, many worlds, pilot wave and QBism. The dots on the four screens are the same dots. A press on a picture shows it alone.",
      scroll: "free",
      hand: {
        down: (p, { keep }) => {
          keep.press = [p.x, p.y];
          return "loose";
        },
        up: (p, state, view) => {
          const { press } = state.keep;
          state.keep.press = null;
          if (!press || Math.hypot(p.x - press[0], p.y - press[1]) > 10) return;
          if (state.params.show !== "all") return void view.set({ show: "all" });
          const found = layout(state).panels.find(({ x, y, w, h }) => p.x >= x && p.x <= x + w && p.y >= y && p.y <= y + h);
          if (found) view.set({ show: found.view });
        },
        cancel: (p, { keep }) => void (keep.press = null),
      },
    }),
    chart: canvas(chart, { label: "The dots counted along the screen, with the chance they are drawn from as a line" }),
  },
  words: [STORY, "Nothing measured here can tell the four apart. Each has |ψ|² for the dots, and gets there by its own road."],
  tell: ({ hits, fringe, met, crossed, checked, bets }, { show, open }) => ({
    story: show === "qbism" && open !== "both" ? ALIKE : STORIES[show],
    figure: [count(hits), `${hits === 1 ? "dot" : "dots"}, the same in all four`],
    key: "Bars count the dots along the screen. The line is |ψ|², the chance that they are drawn from.",
    rows: [
      ["Fringe spacing, λL/d", open === "both" ? fringe.toFixed(1) : "one slit, no fringes"],
      ["Pilot wave: paths that end on their dot", `${count(met)} of ${count(checked)}`],
      ...(open === "both" ? [["Pilot wave: paths that cross the middle", crossed ? String(crossed) : "none"]] : []),
      ["QBism: the two agents' bets differ by", open === "both" ? `${(100 * bets.apart).toFixed(bets.apart < 0.0995 ? 1 : 0)}%` : "nothing, with one slit"],
    ],
  }),
  notes: [
    ["Why the dots are the same", "Each particle gets one random number u from 0 to 1. Its dot is the place on the screen with a share u of |ψ|² below it, which is Born's rule. That one list of dots is in all four pictures. In three of them u stands for nothing that was there before. In the pilot wave it is the start: the place at the slits with a share u of |ψ|² below it. The path from there comes from the guiding equation alone, and it ends on the dot, to three decimals or better."],
    ["Copenhagen", "This is a family of views and not one doctrine. Bohr took the wave as a symbol, so for him there was no real wave to collapse. Heisenberg did speak of a collapse, and von Neumann wrote it down as a rule. So the wave that goes out in the picture can be read as an event or as the end of a calculation. What the views share is that the experiment as a whole gives one result, and chances are all that can be said ahead of it."],
    ["Many worlds", "After Everett. Branches come from decoherence: the screen and all around it take up a record of where the particle is, and the records no longer interfere. That happens gradually and has no sharp grain, so nobody can count the worlds. The picture cuts the screen into as many parts as you like, and only the weight of each part means something. Why weights should act as chances for whoever lives in a branch is argued over: there are derivations of Born's rule, by Deutsch and Wallace among others, and there are critics. The tree follows the first particle of each pass, along the branch that has the dots you see."],
    ["Pilot wave", "After de Broglie and Bohm. The velocity is v = (ħ/m) Im(ψ′/ψ), with the ψ of the other pictures. Paths of one particle never meet, because each place has one velocity. The two halves of this experiment mirror each other, so no path crosses the middle, and a dot in the upper half came through the upper slit. The dots match if the starts are spread as |ψ|², which the theory takes as its equilibrium. The wave is not used up. For several entangled particles the velocity of each depends at once on where the others are, so the theory is openly nonlocal, as Bell's theorem demands of any theory of its kind."],
    ["QBism", "After Fuchs, Mermin and Schack. A quantum state belongs to the agent who uses it and holds what that agent expects from their own actions. So the wave is in what the agents bet, and none is drawn between slits and screen. Born's rule is advice on how bets have to fit together. A friend who has not looked yet rightly keeps the old bets, and neither of the two is wrong."],
    ["Alice's bets and Bob's", "Both know the slits, and neither is certain of the phase φ between the waves from the two. Alice gives every phase the same weight. Bob's weights go as exp(κ cos(φ − π)), which expects a dark middle. A dot at y multiplies the weight of each phase by the chance that this phase gives to y. That is Bayes's rule, and it is the same for both. So the dots draw the bets together, because neither of the two had ruled a phase out: whoever gives a phase no weight at all never comes round to it. Someone sure of φ = 0 bets |ψ|² from the first dot on and has nothing to learn. In many worlds or with a pilot wave, all this would be ignorance of a wave that is there. For a QBist the bets are all there is to the state, and no better one stands behind them. With one slit open there is no phase to be unsure of, and both bet alike."],
    ["Can an experiment decide?", "Not this one. The four agree on every number here, as long as the starts in the pilot wave are spread as |ψ|². Average paths like these were measured with single photons in 2011 (Kocsis and others, Science 332, 1170). All four views predict that result too, so it is no evidence for one of them. Theories in which the wave really collapses, by a law of its own, are something else: they change the numbers, and experiments look for that."],
    ["What it assumes", "One particle without spin, in natural units with ħ = m = 1. It flies to the screen at a steady speed, so the distance from the slits stands for the time, and only the spread along the screen is worked out, exactly. The slits have soft edges: 95% of what one lets through is within its width. Particles that miss the screen are left out. The wave comes past as a train, so that it can be seen to move, and each distance has its brightest place equally bright. Hue is phase. How far across the screen a dot stands means nothing."],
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
  const [wide, tall] = [(w - 2 * gutter - gap[0] * (columns - 1)) / columns, (bottom - head - gap[1] * (rows - 1)) / rows];
  return {
    gutter, head,
    panels: shown.map(([view, title], i) => ({ view, title, x: gutter + (i % columns) * (wide + gap[0]), y: head + Math.floor(i / columns) * (tall + gap[1]), w: wide, h: tall })),
  };
}

function draw(c, state) {
  const { frame, theme, w } = state;
  const { gutter, head, panels } = layout(state);
  const small = w < 620;
  const { hits } = frame;
  // What it is all about, in large letters.
  const words = hits === 0 ? "Four stories of one experiment" : hits === 1 ? "Four stories, the same dot" : `Four stories, the same ${count(hits)} dots`;
  c.font = `${small ? 21 : 30}px ${SERIF}`;
  c.fillStyle = theme.strong;
  c.textAlign = "center";
  c.fillText(words, w / 2, small ? 26 : 38, w - 2 * gutter);
  c.textAlign = "left";
  for (const panel of panels) story(c, state, panel, head);
}

/** One of the four: the flight from the slits, the screen, and to its right what this story says about the chances. */
function story(c, { frame, params, theme, keep, still }, { view, title, x, y, w, h }) {
  const { landed, phase, distance, slits, curve } = frame;
  const title_ = 15;
  const top = y + title_ + 7;
  const tall = h - title_ - 7;
  const strip = Math.min(Math.max(0.1 * w, 30), 64);
  const aside = Math.min(0.29 * w, 260);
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
  const says = [...(two ? ["Alice began with no idea of the phase, Bob with a dark middle."] : []), SAYS[view][landed ? 1 : 0]];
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
  polyline(c, [[screen, top], [screen, top + tall]], theme.rule, 1.5);
  const { dots } = frame;
  const size = Math.max(1.1, Math.min(3.2, 2.2 * Math.sqrt((strip * tall) / 9000) * (dots.length > 1200 ? 0.75 : 1)));
  c.fillStyle = theme.grain;
  const [first, room] = [still ? Math.max(0, dots.length - 2 * 900) : 0, strip - 6];
  for (let i = first; i < dots.length; i += 2) c.fillRect(screen + 3 + dots[i + 1] * room - size / 2, py(dots[i]) - size / 2, size, size);
  // The newest one, for a moment.
  if (landed) {
    const at = [screen + 3 + frame.across * room, py(frame.now.y)];
    const s = Math.min((phase - PASS.land) / 0.12, 1);
    if (s < 1) disc(c, ...at, 4 + 12 * s, null, theme.veil(1 - s), 2);
    disc(c, ...at, 3.2, theme.strong);
  }

  const side = [screen + strip, top, aside, tall];
  if (view === "many-worlds") tree(c, { frame, params, theme, py }, side);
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

/**
 * Every landing splits the branch it happens in. One fan for each of the last passes, along the branch with the dots that show. That branch ends at
 * the height of its dot, where the next landing splits it. The others end in the middle of their stretch of the screen.
 */
function tree(c, { frame, params: { branches: n }, theme, py }, [x, y, w, h]) {
  const { sums, tree: past, landed, phase } = frame;
  const bands = Array.from({ length: n }, (_, i) => {
    const [a, b] = [(240 * i) / n, (240 * (i + 1)) / n];
    const at = (v) => sums[Math.floor(v)] + (sums[Math.min(Math.floor(v) + 1, 240)] - sums[Math.floor(v)]) * (v % 1);
    return { y: REACH * ((a + b) / 240 - 1), weight: at(b) - at(a) };
  });
  const heaviest = Math.max(...bands.map((b) => b.weight));
  const thick = (b) => 3.4 * (b.weight / heaviest);
  const mine = (v) => Math.min(n - 1, Math.max(0, Math.floor(((v + REACH) / (2 * REACH)) * n)));
  const column = (w - 10) / TREE;
  const grown = landed ? Math.min((phase - PASS.land) / 0.16, 1) : 1;
  const last = past.length - 1;
  // The newest fan opens at the right edge, and what is older moves off to the left as it opens.
  const right = past.length > TREE ? TREE + 1 - grown : past.length;
  const at = (i) => x + 3 + (right - (last - i)) * column;
  c.save();
  c.beginPath();
  c.rect(x + 1, y - 2, w, h + 4);
  c.clip();
  past.forEach((v, i) => {
    const from = [at(i) - column, py(i ? past[i - 1] : 0)];
    const s = i === last ? grown : 1;
    const own = mine(v);
    const end = (b) => [from[0] + column * s, from[1] + (py(b.y) - from[1]) * s];
    const branch = (b, colour, wide) => {
      const [ex, ey] = end(b);
      polyline(c, [from, [ex, ey]], colour, wide);
      // It splits as well at the next landing, and only the beginning of that is drawn. The newest have their own dot at the end.
      if (i < last && colour !== theme.strong) for (const lean of [-1, 0, 1]) polyline(c, [[ex, ey], [ex + column * 0.24, ey + lean * column * 0.13]], theme.veil(0.3), Math.max(0.3, wide / 3));
      if (i === last) disc(c, ex, ey, colour === theme.strong ? 3.2 : 1.8, colour);
    };
    bands.forEach((b, j) => j !== own && branch(b, theme.veil(0.4), Math.max(0.35, thick(b))));
    branch({ y: v }, theme.strong, Math.max(1.4, thick(bands[own])));
  });
  c.restore();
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
