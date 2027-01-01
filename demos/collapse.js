// Quantum mechanics beside a theory in which it breaks down: the same particles through the same interferometer, once as Schrödinger's equation has it and once with
// the collapse of CSL, and a map of what experiments have left of that collapse. The physics is in parts/collapse.js.

import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, count, disc, percent, polyline } from "./kit/draw.js";
import { axes, decades, power } from "./kit/axes.js";
import { gentle, touching } from "./kit/gentle.js";
import { canvas } from "./kit/pictures.js";
import { LIMITS, PROPOSED, RUBIDIUM, SODIUM, collisions, landing, needed, perRate, radiusOf, ruledOut, seen, weakest } from "./parts/collapse.js";

const { abs, exp, log, log10, max, min, round } = Math;
const FRINGES = 5; // on each screen
const MOST = 3000; // particles
const BARS = 12; // of the histogram, to a fringe
const LEAST = 0.9; // of the contrast is left where this flight would just notice
/** The map: powers of ten of r_C in metres and of λ in s⁻¹, and points along a line. */
export const MAP = { x: [-8, -2], y: [-20, -4], points: 73 };
const ALONG = Array.from({ length: MAP.points }, (_, i) => MAP.x[0] + ((MAP.x[1] - MAP.x[0]) * i) / (MAP.points - 1));
const CURVE = Array.from({ length: 97 }, (_, i) => 10 ** (i / 8)); // masses along the curve below, from 1 to 10¹² u

// --- the run ------------------------------------------------------------------------------------------------------------------------------
const cutoffOf = (p) => (p.noise === "white" ? Infinity : p.cutoff);
const lines = new Map(); // of the limits, by the cutoff: they are the same for every run
function limitsAt(cutoff) {
  if (!lines.has(cutoff)) {
    if (lines.size > 40) lines.clear();
    const white = cutoff === Infinity ? null : limitsAt(Infinity);
    lines.set(cutoff, LIMITS.map(({ id, most, listens }, i) => (white && !listens ? white[i] : { id, line: ALONG.map((x) => log10(most(10 ** x, cutoff))) })));
  }
  return lines.get(cutoff);
}
let floor = null;
const floorLine = () => (floor ??= ALONG.map((x) => log10(weakest(10 ** x))));

/** The settings with both lengths in metres. On their sliders they are in µm and nm. */
const inMetres = (p) => ({ ...p, apart: p.apart / 1e6, rc: p.rc / 1e9 });
const lossOf = (p) => perRate({ ...p, time: p.flight });
/** What is left of the fringes, by the gas alone and with the collapse as well. */
export const contrasts = (settings) => left(inMetres(settings));
function left(p) {
  const gas = exp(-collisions(radiusOf(p.mass, p.density), p.gas) * p.flight);
  return { quantum: gas, collapse: gas * exp(-p.rate * lossOf(p)) };
}

export class Flights {
  t = 0;
  end = MOST;
  draws = []; // for each particle: which fringe, how far up the screen, and its share of the way through a fringe
  constructor(p, { random = Math.random } = {}) {
    this.random = random;
    this.set(p);
  }
  /** The particles that have landed keep their luck, so a change of settings moves each dot to where the same luck would have put it. */
  set(settings) {
    const p = inMetres(settings);
    this.p = settings;
    this.now = left(p);
    this.places = { quantum: [], collapse: [] };
    this.dots = { quantum: [], collapse: [] };
    this.#land();
    const radius = radiusOf(p.mass, p.density);
    const [less, loss, more] = [0.97, 1, 1.03].map((by) => lossOf({ ...p, mass: p.mass * by }));
    this.about = {
      radius, loss, power: log(more / less) / log(1.03 / 0.97), hits: collisions(radius, p.gas) * p.flight,
      notices: -log(LEAST) / loss, out: ruledOut({ rate: p.rate, rc: p.rc, cutoff: cutoffOf(p) }).map(({ id }) => id), weak: p.rate < weakest(p.rc),
    };
    const key = JSON.stringify([p.mass, p.density, p.apart, p.flight]);
    if (key !== this.key) {
      this.key = key;
      this.reach = ALONG.map((x) => log10(-log(LEAST) / lossOf({ ...p, rc: 10 ** x })));
    }
    const others = JSON.stringify([p.density, p.apart, p.flight, p.rc]);
    if (others !== this.others) {
      this.others = others;
      this.losses = CURVE.map((mass) => lossOf({ ...p, mass }));
    }
    this.curve = CURVE.map((mass, i) => {
      const gas = exp(-collisions(radiusOf(mass, p.density), p.gas) * p.flight);
      return [gas, gas * exp(-p.rate * this.losses[i])];
    });
    return true;
  }
  #land() {
    const n = Math.floor(this.t + 1e-9);
    while (this.draws.length < n) this.draws.push([Math.floor(this.random() * FRINGES), this.random(), this.random()]);
    for (const [name, list] of Object.entries(this.places)) {
      for (let i = list.length; i < n; i++) {
        const [fringe, height, luck] = this.draws[i];
        list.push(landing(luck, this.now[name]));
        this.dots[name].push([fringe + list[i], height]);
      }
    }
  }
  advance(by) {
    this.t += by;
    this.#land();
  }
  frame() {
    const n = this.places.quantum.length;
    return {
      n, ...this.about, contrast: this.now, seen: { quantum: seen(this.places.quantum), collapse: seen(this.places.collapse) },
      dots: { quantum: this.dots.quantum.slice(), collapse: this.dots.collapse.slice() },
      limits: limitsAt(cutoffOf(this.p)), floor: floorLine(), reach: this.reach, curve: this.curve,
    };
  }
}

// --- in words -----------------------------------------------------------------------------------------------------------------------------
const digits = (v, n = 2) => String(+v.toPrecision(n));
/** 3·10⁻¹⁷ */
export function sci(v, n = 2) {
  if (v === 0) return "0";
  let e = Math.floor(log10(v));
  let m = +(v / 10 ** e).toPrecision(n);
  if (m >= 10) [m, e] = [m / 10, e + 1];
  return e >= -2 && e <= 3 ? digits(v, n) : m === 1 ? power(e) : `${m}·${power(e)}`;
}
const unitOf = (v, list) => {
  const [size, name] = list.find(([size]) => v >= size * 0.9995) ?? list.at(-1);
  return `${digits(v / size, 3)} ${name}`;
};
const long = (v) => unitOf(v, [[1, "m"], [1e-2, "cm"], [1e-3, "mm"], [1e-6, "µm"], [1e-9, "nm"]]);
const lasts = (v) => unitOf(v, [[1, "s"], [1e-3, "ms"]]);
const heavy = (v) => (v < 1e4 ? `${digits(v, 3)} u` : `${sci(v, 3)} u`);
const often = (hz) => unitOf(hz, [[1e18, "EHz"], [1e15, "PHz"], [1e12, "THz"], [1e9, "GHz"]]);
const THINGS = [
  [1, "a hydrogen atom"], [4, "a helium atom"], [87, "a rubidium atom"], [720, "a molecule of C₆₀"], [64500, "a haemoglobin molecule"], [2.5e6, "a bacterium's ribosome"], [3.9e7, "a tobacco mosaic virus"],
  [1.6e8, "a flu virus"], [6e11, "a gut bacterium"],
];
function like(mass) {
  const after = THINGS.findIndex(([m]) => m > mass * 0.999);
  const [a, b] = [THINGS[after - 1], after < 0 ? null : THINGS[after]];
  const close = [a, b].filter(Boolean).find(([m]) => abs(log(m / mass)) < log(1.6));
  if (close) return close[1];
  return !b ? `more than ${THINGS.at(-1)[1]}` : `between ${a[1]} and ${b[1]}`;
}
const nameOf = (id) => LIMITS.find((it) => it.id === id).name;
const list = (names) => (names.length < 2 ? names.join("") : `${names.slice(0, -1).join(", ")} and ${names.at(-1)}`);
/** The limits in the words of a sentence. */
const SAID = { xray: "the search for X-rays", space: "LISA Pathfinder", cantilever: "the cantilever", heat: "the cold metals", atoms: "the cold atoms", sodium: "the sodium clusters", rubidium: "the rubidium atoms" };

function story(f, p) {
  const { quantum, collapse } = f.contrast;
  const fringes = quantum < 0.05
    ? `Each particle meets a molecule of gas about ${f.hits < 10 ? digits(f.hits) : count(round(min(f.hits, 1e12)))} times on the way, and that alone wipes out the fringes on both screens. Pump more of the gas out to see anything of the collapse.`
    : collapse > 0.98 * quantum ? "The two screens look the same: for this mass and this flight, the collapse is too slow to matter. Raise the mass."
      : collapse < 0.02 * quantum ? "Quantum mechanics keeps its fringes. The collapse has localised every particle on one path or the other, and only an even spread is left."
        : "The same particles, with the same luck. Quantum mechanics keeps its fringes, and the collapse has blurred some of them away.";
  const estimatedXray = p.noise !== "white" && f.out.includes("xray");
  const out = f.out.filter((id) => !estimatedXray || id !== "xray");
  const seenOut = out.filter((id) => id !== "xray");
  const verdict = f.weak && !out.length ? "This collapse is so weak that a speck just large enough to see could stay in two places for longer than a blink, so it would not do what the theory was made for."
    : !out.length ? "No established limit displayed here rules this collapse out under the chosen assumptions."
      : !seenOut.length ? `Only ${SAID.xray} rules this collapse out${p.noise === "white" ? ", and only if its noise is white up to the frequencies of X-rays" : ""}.`
        : `${list(out.map((id) => SAID[id])).replace(/^./, (c) => c.toUpperCase())} ${out.length > 1 || /s$/.test(SAID[out[0]]) ? "rule" : "rules"} this collapse out.`;
  return `${fringes} ${verdict}${estimatedXray ? " The illustrative finite-cutoff X-ray curve is exceeded; a new spectral fit is needed for a confidence exclusion." : ""}`;
}

// --- the lab ------------------------------------------------------------------------------------------------------------------------------
const flown = (it) => ({ mass: +it.mass.toPrecision(3), density: it.density, flight: +it.time.toPrecision(3), apart: +(it.apart * 1e6).toPrecision(3), gas: 1e-10 });
const typed = { exact: true, log: true };

export default define({
  name: "collapse",
  title: "Quantum mechanics or collapse",
  tab: "Collapse",
  line: "Do heavy things stop interfering? Collapse against quantum mechanics.",
  thumb: { from: 200, to: MOST, seconds: 6, hold: 1, width: 640, params: { mass: 9e7 } },
  params: {
    mass: range("Mass of each particle", [1, 1e12, 1], 1e8, { ...typed, text: heavy, unit: "u" }),
    flight: range("Time in flight", [1e-3, 1000, 1e-3], 1, { ...typed, text: lasts, unit: "s" }),
    apart: range("The two paths, apart by up to", [1e-3, 1e4, 1e-3], 1, { ...typed, text: (v) => long(v / 1e6), unit: "µm" }),
    rate: range("Rate of the collapse, λ", [1e-20, 1e-4, 1e-20], 1e-16, { ...typed, text: (v) => `${sci(v)} a second`, unit: "s⁻¹" }),
    rc: range("Length of the collapse, r_C", [10, 1e7, 1], 100, { ...typed, text: (v) => long(v / 1e9), unit: "nm" }),
    noise: choice("The noise behind it", [["white", "White: every frequency alike"], ["cut", "Fades above a cutoff"]], "white"),
    cutoff: range("Cutoff of the noise", [1e10, 1e20, 1e10], 1e12, { log: true, text: often, when: (p) => p.noise === "cut" }),
    gas: range("Gas left in the chamber", [1e-17, 1e-6, 1e-17], 1e-15, { log: true, text: (v) => `${sci(v)} mbar` }),
    density: range("Density of the particles", [500, 20000, 1], 2200, { advanced: true, ...typed, text: (v) => `${count(round(v))} kg/m³`, unit: "kg/m³", note: "Silica glass has 2,200. For a given mass it sets the size, which matters once a particle is larger than r_C." }),
  },
  presets: {
    "The collapse as first proposed": { rate: 1e-16, rc: 100 },
    "The stronger one, after Adler": { rate: 1e-8, rc: 100 },
    "Rubidium atoms, flown in 2026": flown(RUBIDIUM),
    "Sodium clusters, the record of 2026": flown(SODIUM),
    "A glass bead, flown by nobody yet": { mass: 1e9, density: 2200, flight: 100, apart: 0.1, gas: 1e-17 },
  },
  clock: { unit: "particles", step: 100, pace: (_, run) => 80 + 0.12 * run.t, rest: null },
  still: 1500,
  shape: "tall",
  backends: ["js"],
  simulate: (p, { random }) => new Flights(p, { random }),
  readings: ({ n, contrast, seen: { quantum, collapse }, loss, radius, power: grows, hits, notices, out }, p) => ({
    n, quantum: contrast.quantum, collapse: contrast.collapse, seenQuantum: quantum.contrast, seenCollapse: collapse.contrast, error: collapse.error,
    exponent: loss, radius, grows, hits, notices, ruledOutBy: out.filter((id) => p.noise === "white" || id !== "xray"),
  }),

  pictures: {
    stage: canvas(draw, {
      hint: "Press the map for a collapse of another rate and length.",
      label: "Two screens on which the same particles land, one by quantum mechanics and one with collapse, and a map of the collapse's rate and length with experimental limits and illustrative estimates. A cross on the map marks the collapse in use. The arrow keys move it.",
      hand: gentle({
        down: (at, state, view) => pick(at, state, view),
        move: (at, state, view) => pick(at, state, view, true),
        key: (name, { params: p }, view) => {
          const by = { ArrowLeft: [0, -1], ArrowRight: [0, 1], ArrowDown: [-1, 0], ArrowUp: [1, 0] }[name];
          if (!by) return false;
          view.set({ rate: near(p.rate * 10 ** (by[0] / 5)), rc: near(p.rc * 10 ** (by[1] / 10)) });
        },
      }, { takes: onMap, near: (at, state) => touching(at, crossOf(state)) }),
    }),
    chart: canvas(chart, { label: "What is left of the fringes against the mass of the particles, by quantum mechanics and with collapse" }),
  },

  words: [
    STORY,
    "Quantum mechanics has no size at which it stops. Theories of collapse add one: a faint noise everywhere, which picks one place for anything heavy enough. The best known is CSL, continuous spontaneous localisation. It makes other predictions than quantum mechanics, so experiments can find it or rule it out.",
    "Many worlds and Copenhagen are not compared here, because they cannot be. They are two readings of the same equations and predict the same numbers in every experiment.",
    "On the map, being above a published-model limit excludes that collapse under its assumptions. For finite cutoffs the X-ray curve is only a sensitivity estimate, not a confidence exclusion. Press on the map to try another collapse. The dashed line is what the flight on the left could still notice.",
  ],
  tell: (f, p) => {
    const { quantum, collapse } = f.contrast;
    const apart = needed(quantum, collapse);
    const steep = Number.isFinite(f.power) ? f.power : 2;
    return {
      story: story(f, p),
      figure: [percent(collapse), `contrast with collapse, ${percent(quantum)} without`],
      key: "What is left of the fringes for particles from 1 to $10^{12}\\,\\mathrm{u}$, on the same flight. Solid: quantum mechanics. Coloured: with collapse.",
      rows: [
        ["Ruled out by", f.out.filter((id) => p.noise === "white" || id !== "xray").map(nameOf).join(", ") || "none of these"],
        ...(p.noise !== "white" ? [["X-ray sensitivity estimate", f.out.includes("xray") ? "curve exceeded; not a confidence exclusion" : "curve not exceeded"]] : []),
        ["Seen in these particles", f.n < 20 ? "too few yet" : `${percent(f.seen.collapse.contrast)} with collapse, ${percent(f.seen.quantum.contrast)} without, ± ${(100 * f.seen.collapse.error).toFixed(1)}`],
        ["Particles to notice the loss, $5\\sigma$", apart < 1e15 ? `about ${apart < 1e6 ? count(max(Number(apart.toPrecision(2)), 10)) : sci(apart)}` : "out of reach"],
        ["Smallest λ this flight would notice", `${sci(f.notices)} a second`],
        ["The loss grows with the mass as", `$m${steep > 1.995 ? "²" : `^{${steep.toFixed(2)}}`}$`],
        ["About as heavy as", like(p.mass)],
        ["Radius of a particle", long(f.radius)],
        ["Hits by gas on the way", f.hits < 1e-3 ? "under 0.001" : f.hits < 1e3 ? digits(f.hits) : sci(f.hits)],
      ],
    };
  },
  leavesOut: "Heat radiation and vibration are left out of the ordinary decoherence, so a real experiment loses its fringes sooner. Only one model of collapse is drawn, CSL. Others, such as one that goes by gravity, have limits of their own.",
  notes: [
    ["The model", "CSL with a coupling to mass. A body of mass $m$, in u, that is in two places Δ apart loses its coherence at the rate $\\lambda m^2[1 - \\exp(-\\Delta^2/4r_C^2)]$ while it is small against r_C. The paths move apart evenly and come back, so for a flight of time $T$ the contrast is left at $\\exp(-\\lambda m^2T[1 - \\sqrt{\\pi}\\,\\mathrm{erf}(x)/2x])$ with $x = \\Delta/2r_C$. That is the formula used for atom interferometers and, with the size of the particle added, for clusters. The particles here are solid balls."],
    ["Mass and size", "While the ball is smaller than r_C, all its nucleons are localised together and the loss grows as $m^2$. Once it is larger, only about as many act together as fit within r_C, so for paths far apart the loss grows as $m$. For paths closer than the ball is wide, only the shells that the two places do not share count, and it grows more slowly still."],
    ["Collapse or ordinary decoherence?", "Gas, heat radiation and vibration kill fringes too, on both screens. An experiment tells them apart by changing them: less gas, a colder particle, another charge or another flight time. What they cause changes with them and can be measured and taken off. A collapse would be left over, the same in every vacuum, growing as the square of the mass for a body much smaller than r_C and saturating at separations well beyond r_C for that body. Larger bodies follow the size-dependent scaling above. Here gas is included, nitrogen at room temperature that hits the ball's cross-section, after Romero-Isart (Physical Review A 84, 052121). Single atoms are hit more often than that. Heat radiation and vibration are left out."],
    ["What each line rules out", "Most are at 95% confidence. LISA Pathfinder's put all the noise that it measured down to collapse, and those from heat and rubidium are what their authors allow at most. Fringes test the collapse itself: 7,000-atom sodium clusters (Nature 649, 866, 2026) and rubidium atoms 3 mm apart (arXiv:2605.26860, a preprint). The others look for its side effect, a random push on everything: LISA Pathfinder's cubes in free fall (New Journal of Physics 20, 083022, and arXiv:2501.08971 for their rotation), a layered weight on a cold cantilever (Physical Review Letters 125, 100404), a cloud of atoms at 50 pK (Physica A 462, 764), metals near absolute zero that do not warm up (Physical Review A 97, 052119), and X-rays that pushed charges would give off (XENONnT, arXiv:2506.05507). Read on 25 December 2026. LIGO's and other pendulums' limits lie above LISA Pathfinder's all over this map."],
    ["White or not", "The plain model has noise of every frequency alike. A noise with a cause would fade somewhere, and guesses for where start at about $10^{10}$ Hz. The search for X-rays listens from $2\\cdot10^{17}$ to $3\\cdot10^{19}$ Hz, so any such cutoff takes that limit away, and it is the only one that reaches the first proposal. For a finite cutoff the line is illustrative: it treats all of that range as faint as its upper end. A new fit to the changed spectrum is needed to establish a confidence limit, which need not be stronger than this estimate. The metals listen at the pitch of sound waves as long as r_C. The mechanical ones listen below 4 kHz and the cold atoms at about 1 Hz, so they stay. The noise is taken to fade as $1/(1 + f^2/f_c^2)$. The published treatment of molecules in a beam holds for cutoffs well over $10^{13}$ Hz."],
    ["What else could change them", "A noise field with a temperature of its own would also take energy away. If it is cold, that weakens the limits from heat and from pushes. Those from fringes change only if it is far colder than the 1 K that is usually proposed. That variant is not drawn."],
    ["Two proposals", "The dot is the first proposal, $\\lambda = 10^{-16}$ a second at $r_C = 100$ nm, from Ghirardi, Rimini and Weber (1986). The bars are Adler's (2007), 10⁻⁸ at 100 nm and 10⁻⁶ at 1 µm, each good to a hundred times either way: strong enough for a photograph's silver grains to collapse as they form."],
    ["The grey floor", "Under it the theory would miss its purpose: a disc of graphene 10 µm in radius, just large enough to see, could be in two places 10 µm apart for longer than the 10 ms an eye takes. That criterion is from Toroš, Gasbarri and Bassi (Physics Letters A 381, 3921). Another one moves the floor by some powers of ten, so it is not a limit like the others."],
    ["How it is worked out", "The lines are not traced from the papers' figures. Each is worked out from the number that the experiment measured, with the shape and density of its test mass. For the published models the curves agree to within what can be read off them; the finite-cutoff X-ray curve is an illustrative extrapolation. The colour here is not a phase, as it is elsewhere on this site."],
  ],
});

// --- the picture --------------------------------------------------------------------------------------------------------------------------
const near = (v) => +v.toPrecision(2);
/** Where the two screens and the map are. */
export function plan(w, h, room) {
  const bottom = h - room - 8;
  if (w >= 640 || w > 1.5 * h) {
    const split = min(0.42 * w, 520);
    const tall = (bottom - 14) / 2;
    return {
      screens: [0, 1].map((k) => ({ x: 14, y: 8 + k * (tall + 6), w: split - 22, h: tall - 4 })),
      map: { x: split + 56, y: 14, w: w - split - 56 - 14, h: bottom - 14 - 34 }, small: w < 640,
    };
  }
  const tall = 0.36 * bottom;
  const wide = (w - 30) / 2;
  return { screens: [0, 1].map((k) => ({ x: 10 + k * (wide + 10), y: 6, w: wide, h: tall })), map: { x: 54, y: tall + 26, w: w - 66, h: bottom - tall - 26 - 34 }, small: true };
}
const ups = ({ x, y, w, h }) => [
  (v) => x + ((v - MAP.x[0]) / (MAP.x[1] - MAP.x[0])) * w,
  (v) => y + h - ((v - MAP.y[0]) / (MAP.y[1] - MAP.y[0])) * h,
];
function onMap({ x, y }, { w, h, room }) {
  const { map: m } = plan(w, h, room);
  return x >= m.x && x <= m.x + m.w && y >= m.y && y <= m.y + m.h;
}
/** Where the collapse in use is on the map. */
function crossOf({ params: p, w, h, room }) {
  const [X, Y] = ups(plan(w, h, room).map);
  return { x: X(log10(p.rc) - 9), y: Y(log10(p.rate)) };
}
function pick({ x, y }, { w, h, room }, view, held = false) {
  const { map: m } = plan(w, h, room);
  const [u, v] = [(x - m.x) / m.w, (m.y + m.h - y) / m.h];
  if (!held && !(u >= 0 && u <= 1 && v >= 0 && v <= 1)) return false;
  const inside = (s) => min(max(s, 0), 1);
  view.set({ rc: near(10 ** (9 + MAP.x[0] + inside(u) * (MAP.x[1] - MAP.x[0]))), rate: near(10 ** (MAP.y[0] + inside(v) * (MAP.y[1] - MAP.y[0]))) });
}

function draw(c, state) {
  const { frame: f, w, h, theme, room } = state;
  const { screens, map, small } = plan(w, h, room);
  const tint = theme.apart[1];
  screen(c, screens[0], { theme, small, name: "Quantum mechanics", dots: f.dots.quantum, contrast: f.contrast.quantum, colour: theme.strong });
  screen(c, screens[1], { theme, small, name: "With collapse", dots: f.dots.collapse, contrast: f.contrast.collapse, colour: tint });
  drawMap(c, map, state, tint);
}

/** One screen: the dots, and under them how many landed where, with what is to be expected. */
function screen(c, { x, y, w, h }, { theme, small, name, dots, contrast, colour }) {
  if (h < 24) return;
  c.font = `600 ${small ? 12 : 14}px ${SANS}`;
  c.textBaseline = "alphabetic";
  c.textAlign = "left";
  c.fillStyle = colour;
  c.fillText(name, x, y + 13);
  const top = y + 20;
  const base = y + h - 2;
  const middle = top + 0.56 * (base - top);
  c.fillStyle = theme.well;
  c.fillRect(x, top, w, middle - top);
  const size = small ? 1.4 : 1.8;
  c.fillStyle = theme.grain;
  c.globalAlpha = dots.length > 1500 ? 0.75 : 0.9;
  for (const [u, v] of dots) c.fillRect(x + (u / FRINGES) * (w - size), top + 2 + v * (middle - top - 4 - size), size, size);
  c.globalAlpha = 1;
  const bars = new Array(FRINGES * BARS).fill(0);
  for (const [u] of dots) bars[min(Math.floor(u * BARS), bars.length - 1)]++;
  const mean = max(dots.length / bars.length, 1e-9);
  const up = (base - middle - 8) / 2.35; // the height of the mean
  const wide = w / bars.length;
  c.fillStyle = theme.line;
  bars.forEach((n, i) => {
    const tall = min(n / mean, 2.35) * up;
    if (n) c.fillRect(x + i * wide + 0.5, base - tall, max(wide - 1, 0.5), tall);
  });
  polyline(c, [[x, base], [x + w, base]], theme.rule, 1);
  polyline(c, Array.from({ length: 121 }, (_, i) => [x + (w * i) / 120, base - up * (1 - contrast * Math.cos((2 * Math.PI * FRINGES * i) / 120))]), colour, 2);
}

/** Where along its line each name stands, as a power of ten of r_C, whether above or below it, and how much room it needs. */
const TAGS = {
  xray: [-3.4, 1, 0], space: [-4.15, 1, 0], cantilever: [-6.05, 1, 1], heat: [-7.35, 1, 1], atoms: [-6.5, 1, 2], sodium: [-6.5, -1, 2], rubidium: [-3.55, 1, 1],
};
function drawMap(c, m, { frame: f, params: p, theme, w: all }, tint) {
  if (m.w < 60 || m.h < 50) return;
  const [X, Y] = ups(m);
  const [left, right, top, bottom] = [m.x, m.x + m.w, m.y, m.y + m.h];
  const clip = (y) => min(max(y, top), bottom);
  const level = m.w > 430 && m.h > 300 ? 2 : m.w > 270 && m.h > 200 ? 1 : 0;
  const points = (line) => ALONG.map((x, i) => [X(x), Y(line[i])]);
  // What is ruled out, darker where more of them agree, and the floor.
  const fill = (line, to, style) => {
    c.beginPath();
    c.moveTo(left, to);
    points(line).forEach(([x, y]) => c.lineTo(x, clip(y)));
    c.lineTo(right, to);
    c.closePath();
    c.fillStyle = style;
    c.fill();
  };
  for (const { id, line } of f.limits) if (Math.min(...line) < MAP.y[1] && (p.noise === "white" || id !== "xray")) fill(line, top, theme.veil(id === "xray" ? 0.07 : 0.1));
  fill(f.floor, bottom, theme.veil(0.05));
  const drawn = (line, style, width, dash) => { // only what is inside the frame, cut where it crosses
    let run = [];
    const flush = () => {
      if (run.length > 1) polyline(c, run, style, width, dash);
      run = [];
    };
    const all = points(line);
    all.forEach(([x, y], i) => {
      const inside = y >= top && y <= bottom;
      const before = all[i - 1];
      if (before && (before[1] >= top && before[1] <= bottom) !== inside) {
        const edge = min(before[1], y) < top ? top : bottom;
        run.push([before[0] + ((x - before[0]) * (edge - before[1])) / (y - before[1]), edge]);
        if (!inside) flush();
      }
      if (inside) run.push([x, y]);
    });
    flush();
  };
  c.font = `12px ${SANS}`;
  axes(c, theme, [m.x, m.y, m.w, m.h], {
    bottom: { at: (v) => X(log10(v)), ticks: decades(...MAP.x), name: "Length r_C, m" },
    left: { at: (v) => Y(log10(v)), ticks: decades(...MAP.y).filter((_, i) => i % 4 === 0), name: "Rate λ, 1/s" },
  });
  const hit = new Set(f.out);
  for (const { id, line } of f.limits) drawn(line, hit.has(id) ? theme.strong : theme.soft, hit.has(id) ? 2 : 1.25, id === "xray" && p.noise !== "white" ? [2, 4] : LIMITS.find((it) => it.id === id).fringes ? [5, 3] : []);
  drawn(f.floor, theme.rule, 1, [1, 4]);
  drawn(f.reach, tint, 2, [7, 5]);

  /** Words along a line, a little above it or below. */
  const tag = (line, [at, side, need], words, style) => {
    if (need > level) return;
    const i = min(max(round(((at - MAP.x[0]) / (MAP.x[1] - MAP.x[0])) * (MAP.points - 1)), 1), MAP.points - 2);
    const [x, y] = [X(ALONG[i]), Y(line[i])];
    const long = c.measureText(words).width;
    const turn = Math.atan2(Y(line[i + 1]) - Y(line[i - 1]), X(ALONG[i + 1]) - X(ALONG[i - 1]));
    const [dx, dy] = [(Math.cos(turn) * long) / 2 + 6, (abs(Math.sin(turn)) * long) / 2 + 12];
    if (x - dx < left || x + dx > right || y - dy < top || y + dy > bottom) return;
    c.save();
    c.translate(x, y);
    c.rotate(turn);
    c.fillStyle = style;
    c.textAlign = "center";
    c.fillText(words, 0, side > 0 ? -5 : 14);
    c.restore();
  };
  for (const { id, line } of f.limits) tag(line, TAGS[id], id === "xray" && p.noise !== "white" ? "X-rays (estimate)" : nameOf(id), hit.has(id) ? theme.ink : theme.soft);
  tag(f.reach, [-3.1, -1, 1], "this flight would notice", tint);
  if (level > 0) {
    c.textAlign = "center";
    c.fillStyle = theme.soft;
    c.fillText("too weak to matter", max(X(-7.1), left + 6 + c.measureText("too weak to matter").width / 2), Y(-19.4));
    c.fillText("not ruled out", X(-4.9), Y(-17.6));
  }

  // What was proposed, and the collapse in use.
  const [rate, rc] = PROPOSED.grw;
  disc(c, X(log10(rc)), Y(log10(rate)), 3.5, theme.strong);
  if (level > 0) {
    const words = "first proposal";
    const [x, y] = [X(log10(rc)) - 14 - c.measureText(words).width, Y(log10(rate))];
    c.textAlign = "left";
    c.fillStyle = theme.ink;
    c.fillText(words, max(x, left + 5), x < left + 5 ? y - 15 : y + 4);
  }
  for (const [value, length, either] of PROPOSED.adler) {
    const [x, y] = [X(log10(length)), log10(value)];
    polyline(c, [[x, Y(y - either)], [x, Y(min(y + either, MAP.y[1]))]], theme.strong, 1.5);
    disc(c, x, Y(y), 3, theme.strong);
  }
  if (level > 1) c.fillText("Adler", X(-6) + 7, Y(-5.4));
  const [px, py] = [X(log10(p.rc) - 9), Y(log10(p.rate))];
  for (const [style, width] of [[theme.paper, 6], [tint, 2.5]]) {
    polyline(c, [[max(px - 11, left), py], [min(px + 11, right), py]], style, width);
    polyline(c, [[px, max(py - 11, top)], [px, min(py + 11, bottom)]], style, width);
  }
}

function chart(c, { frame: f, params: p, w, h, theme }) {
  const base = h - 18;
  const [x, y] = [(e) => 6 + (e / 12) * (w - 12), (v) => base - v * (base - 8)];
  c.font = `12px ${SANS}`;
  polyline(c, [[0, base], [w, base]], theme.rule, 1);
  const at = log10(p.mass);
  polyline(c, [[x(at), base], [x(at), 4]], theme.line, 1);
  for (const [k, colour] of [[1, theme.apart[1]], [0, theme.strong]]) {
    polyline(c, f.curve.map((it, i) => [x(i / 8), y(it[k])]), colour, 2);
    disc(c, x(at), y(k ? f.contrast.collapse : f.contrast.quantum), 3.5, colour);
  }
  c.fillStyle = theme.soft;
  c.textBaseline = "alphabetic";
  for (const e of [0, 3, 6, 9, 12]) {
    c.textAlign = e === 0 ? "left" : e === 12 ? "right" : "center";
    c.fillText(e === 12 ? "10¹² u" : power(e), e === 0 ? 4 : e === 12 ? w - 4 : x(e), h - 4);
  }
}
