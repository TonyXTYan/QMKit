// A quantum field: a line or a sheet of balls on springs, one at each place. A ripple of it races light and draws level as its mass goes to zero, a poke spreads,
// one wave of it is an oscillator whose rungs are particles, and with none of them it still jitters. The physics is in demos/parts/quantum-field.js.

import { STORY, choice, define, range } from "./kit/define.js";
import { percent } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";
import { ETA, FINEST, HBARC, MOST, NEUTRAL_PION, PATCH, Pokes, RACE, Race, SHEET, expected, seenIn, speedOf, throwVacuum, vacuumOf, waveOf } from "./parts/quantum-field.js";
import { chart, draw, forget, lookAt } from "./parts/field-view.js";
import { IN_JS, InRust, OnCard, RADII } from "./parts/field-work.js";
import { NUCLEAR } from "./parts/units.js";

const { PI, abs, cos, exp, ceil, hypot, log10, max, min, round } = Math;
const POKED = 24; // fm/c that a poke is watched, until a hand has made one

/** The field with a clock in fm/c. Each view goes to any time at once. On a graphics card, `pending` promises the heights of the sheet for the frame that is next. */
export class Field {
  t = 0;
  #random;
  #own = false; // whether a hand has poked it
  #asked = null; // what the card is working on, or has done
  constructor(params, { random = Math.random, gpu = null, rows = null, by = "js" } = {}) {
    this.#random = random;
    this.work = by !== "js" && rows?.open ? new InRust(rows.open()) : IN_JS;
    this.card = gpu && new OnCard(gpu);
    this.luck = throwVacuum(random);
    this.params = {};
    this.set(params);
  }
  set(params) {
    const was = this.params;
    this.params = params;
    const other = (...names) => names.some((name) => params[name] !== was[name]);
    if (other("show")) this.t = 0;
    if (other("show", "size")) {
      this.pokes = new Pokes(params.size, this.work);
      this.#own = false;
      this.pokes.add(0, 0, 0);
    }
    if (params.show === "race") {
      if (!this.race || other("momentum", "packet")) this.race = new Race({ mass: params.mass, momentum: params.momentum, size: params.packet }, this.work);
      else if (this.race.mass !== params.mass) this.race.set(params.mass);
    }
    if (params.show === "vacuum" && (!this.empty || other("mass", "balls", "show"))) this.#measure();
    this.t = min(this.t, this.end);
    return true;
  }
  get end() {
    const { show } = this.params;
    return show === "race" ? RACE.end : show === "poke" && !this.#own ? POKED : Infinity;
  }
  #measure() {
    const { mass, balls: n } = this.params;
    const heights = vacuumOf(mass, n, this.luck);
    this.empty = { heights, n, step: PATCH / n, ...expected(mass, n), seen: seenIn(heights, n) };
  }
  seek(t) {
    this.t = min(max(t, 0), this.end);
  }
  advance(by) {
    this.seek(this.t + by);
  }
  /** A poke at a place on the sheet, in fm from its middle. */
  poke(x, y) {
    if (this.params.show !== "poke" || max(abs(x), abs(y)) > SHEET.size / 2) return;
    if (!this.#own) this.pokes.list = []; // the one that was there to begin with
    this.#own = true;
    this.pokes.add(x, y, this.t);
  }
  /** Another measurement of the vacuum. */
  again() {
    this.luck = throwVacuum(this.#random);
    if (this.params.show === "vacuum") this.#measure();
  }
  destroy() {
    this.card?.destroy();
  }
  /** What does the work where the card has none, and why. */
  get instead() {
    return this.card && this.params.show !== "poke" ? { backend: this.work.id, why: "the graphics card has work here only in “Poke it”" } : null;
  }
  get pending() {
    const { t, params: { show, mass, sheet, size }, pokes } = this;
    if (!this.card || show !== "poke") return null;
    const key = [t, mass, sheet, size, ...pokes.list.flatMap((p) => [p.x, p.y, p.t])].join();
    if (this.#asked?.key !== key) {
      const { pokes: list, ...rest } = pokes.rings(mass, t);
      const asked = (this.#asked = { key, rest, heights: null });
      asked.ready = this.card.sheet(list, sheet, SHEET.size).then((heights) => void (asked.heights = heights));
    }
    return this.#asked.ready;
  }
  /** The poked sheet now: from the card, if it has been waited for. */
  #sheet() {
    const { t, params: { mass, sheet } } = this;
    void this.pending;
    return this.#asked?.heights ? { heights: this.#asked.heights, ...this.#asked.rest } : this.pokes.at(mass, t, sheet);
  }
  frame() {
    const { t, params: { show, mass, number, state, quanta, size } } = this;
    const base = { show, mass, t };
    if (show === "race") return { ...base, race: { ...this.race.at(t), speed: this.race.own.speed, energy0: this.race.own.energy }, trail: this.race.trail };
    if (show === "poke") return { ...base, ...this.#sheet(), n: this.params.sheet, radius: size, step: RADII.step };
    if (show === "vacuum") return { ...base, ...this.empty };
    const wave = waveOf(mass, number);
    let share = exp(-quanta);
    const chances = Array.from({ length: MOST + 1 }, (_, n) => {
      if (wave.omega === 0) return 0; // no rungs to be found on
      if (state !== "ripple") return n === quanta ? 1 : 0;
      if (n) share *= quanta / n;
      return share;
    });
    return { ...base, wave, angle: wave.omega * t, chances };
  }
}

/** A share of c with as many digits as tell it from 1. */
export const share = (v) => (v > 1 - 1e-12 ? "1" : v.toFixed(min(max(2, ceil(-log10(1 - v)) + 1), 9)));
const mev = (v) => (v >= 9999.5 ? `${(v / 1000).toPrecision(3)} GeV` : `${v < 99.5 ? +v.toPrecision(3) : round(v)} MeV`);
const NAMED = [[NEUTRAL_PION, "the neutral pion's"], [ETA, "the eta's"]];
const massText = (v) => (v === 0 ? "none" : `${v} MeV/c²${NAMED.filter(([m]) => abs(m - v) < 1).map(([, name]) => `, ${name}`).join("")}`);
const on = (...shows) => (p) => shows.includes(p.show);

const STORIES = {
  race(f, p, say) {
    const { speed, light, place } = f.race;
    const who = p.state === "particle" ? "The particle" : "The ripple";
    if (f.mass === 0) return `${who} has no mass, so it keeps level with light all the way. Every wave in it travels at exactly $c$, short or long, so it also keeps its shape.`;
    if (speed > 0.995) return `Nearly level with light: after ${say(RACE.end, "length", `${RACE.end} fm`)} it will be ${say(RACE.end * (1 - speed), "length", `${(RACE.end * (1 - speed)).toPrecision(2)} fm`)} behind. Take the last of the mass away and there is nothing left between them.`;
    return `${who} is ${light - place < 0.05 ? "about to fall" : "falling"} behind the flash of light. Slide the mass down to zero and watch its trail swing over onto light's.`;
  },
  poke: (f) => (f.mass === 0 ? "Without a mass the front of the ripple runs with the ring, which is light. Press anywhere on the sheet to poke it."
    : `The front still runs with the ring, which is light, but it is faint: with a mass most of the ripple lags behind and goes on swinging where you poked. Press anywhere on the sheet to poke it.`),
  modes(f, p, say) {
    const { n, energy, momentum } = f.wave;
    const many = p.quanta === 1 ? "one particle" : p.quanta ? `${p.quanta} particles` : "no particles";
    if (f.wave.omega === 0) return "Without a mass nothing pulls the whole line back. This wave is no oscillator: it has no rungs, so no particles, and no lowest state either. Light has none at rest.";
    if (p.quanta === 0) return "No particles, on the lowest rung. The wave still has half a rung of energy, and the haze shows where each ball might be found: never quite at rest.";
    const cost = n === 0 ? `Each rung is a particle at rest and costs its $mc^2$, ${say(energy, "energy", mev(energy))}.`
      : `Each rung is one more particle with a momentum of ${say(momentum, "momentum", `${round(momentum)} MeV/c`)}, and costs ${say(energy, "energy", mev(energy))}.`;
    return p.state === "ripple" ? `A ripple: the line swings, and holds ${many} on average but no exact number. ${cost}` : `Exactly ${many}. The balls stay put on average, and only the haze of where they might be has changed. ${cost}`;
  },
  vacuum: (f, p, say) => (f.mass === 0 ? "There is no particle here, and the field is not zero all the same. Without a mass even places far apart jitter partly together."
    : `There is no particle here, and the field is not zero all the same. Places closer than about ${say(HBARC / f.mass, "length", `${(HBARC / f.mass).toPrecision(2)} fm`)} jitter together. More mass makes that shorter.`),
};

export default define({
  name: "quantum-field",
  title: "A quantum field",
  line: "Springs at every place, ripples that are particles, and a mass to take away.",
  modes: "show",
  shape: "tall",
  thumb: { from: 0, to: RACE.end, params: { mass: 180 }, seconds: 7, hold: 0.8, width: 620 },
  params: {
    show: choice("Show", [["race", "Race light"], ["poke", "Poke it"], ["modes", "Particles"], ["vacuum", "Empty space"]], "race"),
    mass: range("Mass", [0, 600, 1], 250, { of: "mass", text: massText }),
    state: choice("The field holds", [["ripple", "a ripple"], ["particle", "an exact number of particles"]], "ripple", { when: on("race", "modes") }),
    momentum: range("Momentum", [150, 600, 10], 250, { of: "momentum", text: (v) => `${v} MeV/c`, when: on("race") }),
    number: range("Waves along the line", [0, 8, 1], 2, { whole: true, when: on("modes") }),
    quanta: range("Particles", [0, MOST, 1], 3, { whole: true, when: on("modes"), text: (v, p) => (p?.state === "ripple" ? `${v} on average` : String(v)) }),
    balls: choice("Balls along each side", [[13, "13"], [23, "23"], [35, "35"], [FINEST, String(FINEST)]], 23, { whole: true, when: on("vacuum") }),
    sheet: choice("Balls along each side of the sheet", [[37, "37"], [SHEET.lines, String(SHEET.lines)], [145, "145"], [289, "289"]], SHEET.lines, { whole: true, advanced: true, when: on("poke"), note: "Every one is worked out for every picture. More than 73 are for Rust or a graphics card. Without one to draw them, every second, fourth or eighth is shown." }),
    packet: range("Width of the packet", [2.5, 7, 0.1], 3.5, { of: "length", as: "width", advanced: true, when: on("race"), text: (v) => `${v.toFixed(1)} fm`, note: "A wider packet has a sharper momentum, so with a mass it spreads less on the way." }),
    size: range("Radius of a poke", [0.9, 2.5, 0.1], 1.4, { of: "length", advanced: true, when: on("poke"), text: (v) => `${v.toFixed(1)} fm`, note: "The field is pushed up by $(1 - r^2/a^2)^3$ within this radius a, and not at all outside." }),
  },
  presets: {
    "Take the mass away": { show: "race", mass: 0 },
    "A neutral pion": { show: "race", mass: round(NEUTRAL_PION), momentum: 200 },
    "Heavy and slow": { show: "race", mass: 600, momentum: 200 },
    "A particle at rest": { show: "modes", number: 0, quanta: 1, mass: round(NEUTRAL_PION) },
  },
  buttons: [
    { label: "Measure again", act: "again", main: true, when: (p) => p.show === "vacuum" },
  ],
  units: { ...NUCLEAR, also: ["energy", "density"] },
  clock: { unit: "fm/c", rest: 2, step: 1, pace: (p) => (p.show === "modes" ? 1.6 : p.show === "poke" ? 3.4 : 7.5), real: { unit: "ys", of: "time", per: () => 3.33564 } },
  still: 40,
  backends: ["js", "rust", "webgpu"],
  easy: true,
  simulate: (params, more) => new Field(params, more),
  readings: (f) => ({
    mass: f.mass,
    ...(f.race && { speed: f.race.speed, behind: f.race.light - f.race.place, energy: f.race.energy0 }),
    ...(f.wave && { energy: f.wave.energy, momentum: f.wave.momentum, speed: f.wave.speed }),
    ...(f.correlation && { spread: Math.sqrt(f.correlation[0]), restEnergy: f.energy }),
    ...(f.fronts && { front: f.fronts.at(-1)?.r ?? null }),
  }),
  pictures: {
    stage: canvas(draw, {
      numbers: true,
      home: (aspect) => ({ yaw: 0.52, pitch: aspect < 0.9 ? 0.82 : 0.66 }),
      low: 0.2,
      high: 1.35,
      forget,
      hint: ({ show }) => (show === "poke" ? "Press the sheet to poke it, or drag to turn it." : null),
      label: "A flash of light and a ripple on a line of balls on springs, let go together, with their trails under them. With a mass the ripple falls behind, and without one it keeps level. Other views show a sheet of balls that can be poked, one wave beside its ladder of particles, and the jitter of empty space.",
      hand: {
        down(p, state) {
          if (state.params.show !== "poke" || !state.angle) return false;
          const [x, y] = lookAt(state, SHEET.size, 2.2).under(p.x, p.y);
          if (max(abs(x), abs(y)) > SHEET.size / 2) return false;
          state.keep.press = { x: p.x, y: p.y, at: [x, y] };
          state.keep.from = { x: p.x, y: p.y };
          return "loose";
        },
        move(p, { keep }, view) {
          if (keep.press && hypot(p.x - keep.press.x, p.y - keep.press.y) > 8) keep.press = null; // a drag turns the view
          if (!keep.press && keep.from) view.turn((keep.from.x - p.x) * 0.006, p.touch ? 0 : (p.y - keep.from.y) * 0.005);
          keep.from = { x: p.x, y: p.y };
          return false;
        },
        up(p, { keep }, view) {
          if (!keep.press) return false;
          view.act("poke", ...keep.press.at);
          view.play();
          keep.press = null;
          return true;
        },
        cancel: (p, { keep }) => Boolean((keep.press = null)),
      },
    }),
    chart: canvas(chart, { label: "Speed against mass, a cut through the ripple, energy against momentum, or how alike the field is at two places, for each of the four views" }),
  },
  words: [
    "A field has a value at every place. Picture a ball at each, joined to its neighbours by springs. The mass of the field's particles is a second spring, which ties every ball to its own place.",
    STORY,
  ],
  tell(f, p, say) {
    const fm = (v, digits) => say(v, "length", `${digits ? v.toPrecision(digits) : v.toFixed(1)} fm`);
    const story = STORIES[f.show](f, p, say);
    if (f.show === "race") {
      const { speed, light, place, energy0 } = f.race;
      return {
        story,
        figure: [f.mass === 0 ? "$c$" : `${share(speed)} $c$`, "speed of the ripple"],
        key: `Speed against mass, at a momentum of ${say(p.momentum, "momentum", `${p.momentum} MeV/c`)}. It reaches $c$ at no mass, and only there.`,
        rows: [["Behind light now", f.mass === 0 ? "0" : fm(light - place, 3)], ["Energy of one particle", say(energy0, "energy", mev(energy0))], ["The crests run at", f.mass === 0 ? "$c$" : `${(1 / speedOf(f.mass, p.momentum)).toFixed(2)} $c$`]],
      };
    }
    if (f.show === "poke") return { story, figure: [f.fronts.length ? fm(f.fronts.at(-1).r) : "none", "where light has got to since the last poke"], key: "The ripple along a line from the middle of the last poke, drawn to its own height. Dashed: light." };
    if (f.show === "modes") {
      const { n, energy, momentum, speed } = f.wave;
      return {
        story,
        figure: f.wave.omega === 0 ? ["none", "no particles without a mass and a momentum"] : [say(energy, "energy", mev(energy)), "for each particle in this wave"],
        key: "Energy of one particle against its momentum, with a dot for every wave that fits. The dashed line is light's.",
        rows: [["Momentum", say(momentum, "momentum", `${round(momentum)} MeV/c`)], ["Speed", n === 0 ? (f.mass ? "0" : "none") : f.mass === 0 ? "$c$" : `${share(speed)} $c$`], ["Found with three or more", f.wave.omega === 0 ? "none" : percent(1 - f.chances[0] - f.chances[1] - f.chances[2])]],
      };
    }
    return {
      story,
      figure: [say(f.energy, "density", `${mev(f.energy)}/fm²`), "of energy at rest for the area, with balls this far apart"],
      key: "How much the field at two places has in common, against their distance. Line: the average over many measurements. Dots: this one.",
      rows: [["Balls are apart by", say(f.step, "length", `${f.step.toFixed(2)} fm`)], ["Range that the mass gives, $\\hbar/mc$", f.mass === 0 ? "none" : fm(HBARC / f.mass, 3)]],
    };
  },
  leavesOut: "Every meeting of particles: the field is free, so nothing is scattered and nothing is made. It has no spin and lives on a line or a sheet and not in space.",
  notes: [
    ["The field", "A real field φ without interactions: $\\partial^2\\varphi/\\partial t^2 = c^2\\nabla^2\\varphi - (mc^2/\\hbar)^2\\varphi$. The springs between neighbours give the first term and the springs to each ball's own place the second. So a wave swings at $\\omega^2 = c^2k^2 + (mc^2/\\hbar)^2$, which times $\\hbar^2$ is Einstein's $E^2 = p^2c^2 + m^2c^4$."],
    ["Why no mass means $c$", "A packet travels at the slope of ω against $k$, $v = c^2k/\\omega = pc^2/E$. With a mass that is always less than $c$. Without one ω is $ck$, a straight line, so the slope is $c$ for every wave. That is also why the packet keeps its shape. With a mass long waves are slower than short ones, and it spreads."],
    ["The crests are faster than light", "The coloured stripes in the trail run at $\\omega/k$, which is $c^2/v$ and so above $c$. They carry nothing. What can be noticed is the packet, and its front."],
    ["A ripple or a particle", "A ripple in which the balls really move has no exact number of particles. It is what a laser makes of light. With exactly one particle the mean of every ball is zero, all the time, and what travels is energy, drawn as bars. Both have the same wavefunction, so both have the same trail. Colour is its phase."],
    ["Nothing outruns the ring", "A poke spreads no further than light, whatever the mass. On the sheet, unlike on the line, it leaves some of itself behind even without a mass, because a flat world has echoes."],
    ["A wave is an oscillator", "Every wave of the line swings by itself, like one ball on one spring. So its energy goes in equal steps of $\\hbar\\omega$, and a step is a particle. The haze is where the balls might be found, and the heights are in units of the lowest state's own spread."],
    ["Empty space", "The sheet shows one result of measuring the field at every ball in its lowest state. It is not a film: the lowest state does not change with time, and nothing in it carries a message. Finer balls let in shorter waves, so the jitter and the energy at rest grow without end. In a square fm the energy goes up eightfold for balls half as far apart. How empty space really keeps this from mattering is not settled by this model."],
    ["The numbers", "Lengths are in fm, $10^{-15}$ m, and light crosses one in $3.3 \\times 10^{-24}$ s. The neutral pion, 135 MeV/c², is a particle of just this kind of field, as long as one does not look closely enough to see its quarks. The flash of light has the same waves as the packet and no mass. That light also has a polarisation makes no difference to its speed."],
    ["How it is worked out", "Every wave turns at its true ω, so nothing here is slower than it should be because of the grid. A chain of real balls would be: its short waves lag even without a mass. The balls are only where the smooth field is looked at. Empty space is the exception. There the balls set the shortest wave. JavaScript, Rust or the graphics card can add the waves up, as the advanced settings say."],
    ["Next to the other labs", "Nothing meets anything here. How particles of several fields meet is in the Standard Model lab. One wave of light by itself is in Count the photons, and with an atom in An atom and light trading a quantum."],
  ],
});
