// Light through polarising filters and wave plates in a row, as a bright beam or one photon at a time. Each piece can be turned by hand. Hue is the direction of the
// polarisation, which is the phase between the two circular states that any other is made of; circular light has no direction and no colour.

import { axes, even } from "./kit/axes.js";
import { css, phaseColour } from "./kit/colour.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, count, disc, glow, percent, polyline } from "./kit/draw.js";
import { Globe } from "./kit/globe.js";
import { canvas } from "./kit/pictures.js";
import { Photons, degree, field, ladder, light, plate, split, stages } from "./parts/polarisers.js";

const PLACES = 5;
const SPLITTER = PLACES + 1; // stands for the beam splitter where a number says which piece is meant
const FLIGHT = 2.4; // seconds that a drawn photon takes from the lamp to the detector, at two photons a second and at fewer
const SHOWN = 24; // photons drawn in the row at once, at most
const TURN = 1.6; // seconds in which the drawn wave moves on by one length
const STEP = 2.5; // degrees that a hand turns a piece by at a time
const TRIED = 20; // the most filters between the first and the last
const KINDS = [["filter", "Filter"], ["half", "Half-wave plate"], ["quarter", "Quarter-wave plate"], ["none", "Nothing"]];
const SHORT = { filter: "Filter", half: "λ/2 plate", quarter: "λ/4 plate" };
const DELAY = { half: 180, quarter: 90 };
const NAMES = ["first", "second", "third", "fourth", "fifth"];

const all = Array.from({ length: PLACES }, (_, i) => i + 1);
/** How a rate looks: the photons fly faster in the picture, closer together and drawn smaller, and of very many only one in `every` is drawn. */
export function look(rate) {
  const flight = rate <= 2 ? FLIGHT : Math.max(0.5, FLIGHT * (2 / rate) ** 0.22);
  return { flight, every: Math.ceil((rate * flight) / SHOWN), size: rate <= 2 ? 1 : 0.6 };
}
const own = (p) => p.row === "own";
const single = (p) => p.light === "photons";
const two = (p) => p.detector === "two";
/** The setting that turns a piece, or the beam splitter. */
const angleOf = (i) => (i === SPLITTER ? "split" : `angle${i}`);
const degrees = (v) => `${+(+v).toFixed(1)}°`;
const turned = (v) => ((v % 180) + 180) % 180;

/** One place of the row as the physics has it, or null where nothing stands. */
function pieceOf(p, i) {
  const kind = p[`piece${i}`];
  const angle = p[`angle${i}`];
  if (kind === "none") return null;
  return kind === "filter" ? { kind, angle, passes: p.passes / 100, leaks: p.leaks / 100 } : { kind, angle, delay: DELAY[kind] * p.delay };
}
/** What stands in the row: `{ i, kind, angle, … }`, with the place `i` that a piece has, from 1, or null for the filters of a ladder. */
export function rowOf(p) {
  if (!own(p)) return ladder(p.steps, { passes: p.passes / 100, leaks: p.leaks / 100 }).map((it) => ({ ...it, i: null, kind: "filter" }));
  return all.map((i) => ({ i, ...pieceOf(p, i) })).filter(({ kind }) => kind);
}
const startOf = (p) => light(p.source, p.aim);

/** The shares that reach the detectors against the angle of one piece, or against the number of filters in between: one line for each detector. */
function curveOf(p) {
  const start = startOf(p);
  const lines = (at, row, angle = p.split) => {
    const last = stages(start, row).at(-1);
    return [at, ...(two(p) ? split(last, angle).map(([s0]) => s0) : [last[0]])];
  };
  if (!own(p)) {
    const more = { passes: p.passes / 100, leaks: p.leaks / 100 };
    return { of: "steps", at: p.steps, points: Array.from({ length: TRIED + 1 }, (_, n) => lines(n, ladder(n, more))) };
  }
  const row = rowOf(p);
  if (two(p) && (p.swept === SPLITTER || !row.length)) return { of: "angle", i: SPLITTER, at: p.split, points: Array.from({ length: 91 }, (_, k) => lines(2 * k, row, 2 * k)) };
  const it = row.find(({ i }) => i === p.swept) ?? row[0];
  if (!it) return null;
  return { of: "angle", i: it.i, at: it.angle, points: Array.from({ length: 91 }, (_, k) => lines(2 * k, row.map((piece) => (piece === it ? { ...it, angle: 2 * k } : piece)))) };
}

/** Sends photons at a steady rate, and counts each once it has come to its end. */
class Bench {
  t = 0;
  sent = 0;
  latest = [];
  waiting = []; // the ends of those on their way
  constructor(params, { random = Math.random } = {}) {
    this.params = params;
    this.pieces = rowOf(params);
    this.photons = new Photons(startOf(params), this.pieces, { random, splitter: two(params) ? params.split : null });
    this.curve = curveOf(params);
    this.from = [0, 0]; // the time and the photon from which the rate counts
  }
  set(params, changed) {
    if (!changed.every((k) => ["rate", "light", "swept"].includes(k))) return false;
    if (changed.includes("rate")) this.from = [this.t, this.sent];
    this.params = params;
    if (changed.includes("swept")) this.curve = curveOf(params);
    return true;
  }
  advance(by) {
    this.t += by;
    const [t0, n0] = this.from;
    const { rate } = this.params;
    const { flight, every, size } = look(rate);
    const drawn = this.latest.filter((it) => it.at + it.flight + 1 > this.t); // a second more, for the flash at its end
    while (this.sent < n0 + Math.floor((this.t - t0) * rate + 1e-6)) {
      this.sent++;
      const stop = this.photons.send();
      const way = stop === null ? this.photons.choose() : 0;
      const at = t0 + (this.sent - n0) / rate;
      this.waiting.push({ end: at + flight, stop, way });
      if (this.sent % every === 0) drawn.push({ n: this.sent, at, stop, way, flight, size });
    }
    this.latest = drawn.slice(-2 * SHOWN - 40);
    this.waiting = this.waiting.filter(({ end, stop, way }) => { // after a change of rate the later ones may be the first to arrive
      if (end > this.t + 1e-6) return true;
      this.photons.count(stop, way);
      return false;
    });
  }
  frame() {
    const { photons, latest, curve } = this;
    const { n, passed, through, states, chances } = photons;
    const expected = states.at(-1)[0];
    const off = (k) => { // the standard error of a share, not zero for none or for all
      const mean = (k + 1) / (n + 2);
      return Math.sqrt((mean * (1 - mean)) / (n + 3));
    };
    const both = two(this.params) ? split(states.at(-1), this.params.split) : null; // the light on its two ways
    // What each detector sees: the share expected, those counted and their share with its error.
    const seen = (both ?? [states.at(-1)]).map(([s0], way) => {
      const k = both ? photons.ways[way] : through;
      return { share: s0, count: k, measured: n ? k / n : null, error: off(k) };
    });
    return { both, seen, states, chances, share: expected, n, passed: passed.slice(), through, measured: n ? through / n : null, error: off(through), latest, curve };
  }
}

// --- what it says -------------------------------------------------------------------------------------------------------------------
const none = (v) => v < 1e-9;
const isFilter = ({ kind }) => kind === "filter";
/** Whether a row is, but for empty places, just these filters at just these angles, none with a flaw. */
const areFilters = (p, row, angles) => p.source === "plain" && p.passes === 100 && p.leaks === 0 && row.length === angles.length && row.every((it, i) => isFilter(it) && it.angle % 180 === angles[i] % 180);

/** What the row does, and then what the beam splitter does with the light that comes to it. */
function story(p, frame) {
  const row = storyOfRow(p, frame);
  if (!two(p) || none(frame.share)) return row;
  const ahead = degrees(p.split);
  return `${row} ${single(p)
    ? `At the beam splitter a photon goes whole one way or the other, never both: ahead with the chance that a filter at ${ahead} would let it through, and aside otherwise.`
    : `The beam splitter sends the part of the field along ${ahead} ahead and the part across that aside. It absorbs nothing, so the two add up to all that came.`}`;
}
function storyOfRow(p, { share: out, states }) {
  const row = rowOf(p);
  const photons = single(p);
  const flawless = p.passes === 100 && p.leaks === 0;
  if (!own(p) && p.steps) { // with none in between it is a row like any other
    const each = degrees(90 / (p.steps + 1));
    if (none(states[1][0])) return "The first filter stands across the light and stops all of it, so there is nothing for the others to lead round.";
    if (!flawless) {
      return `Every filter stands ${each} on from the one before, and leads the ${photons ? "photons" : "light"} round. ${p.passes < 100 ? `But each also takes ${100 - p.passes}% of what it should pass, so beyond some number more filters lose more, not less.` : "These also let through some of what is polarised across them, so the numbers are not those of perfect filters."}`;
    }
    if (photons) return `Every filter stands ${each} on from the one before, so a photon gets through each after the first with the chance $\\cos^2$ ${each}, and comes out turned by as much. ${p.steps > 3 ? "Many easy questions lead it round to where one hard question would have stopped it." : "More filters in between make each step easier."}`;
    const most = p.source === "plain" ? ". In the limit half of the light gets through, all that the first one leaves" : ". In the limit nothing is lost after the first one";
    return `Every filter stands ${each} on from the one before, and turns the light by that much for the small price of a factor $\\cos^2$ ${each}. ${p.steps > 3 ? `The more filters there are, the less is lost${most}.` : "More filters in between lose less."}`;
  }
  if (!row.length) return photons ? "With nothing in the way every photon arrives." : "With nothing in the way all the light arrives.";
  if (areFilters(p, row, [0, 90])) {
    return photons
      ? "A photon that has got through the first filter is polarised along it. The last one stands across that, and its chance there is $\\cos^2$ 90°, which is none. Now put a third filter between the two."
      : "Behind the first filter the field swings along its axis only. The last one stands across that, so there is nothing for it to let through. Now put a third filter between the two.";
  }
  if (areFilters(p, row, [0, 45, 90])) {
    return photons
      ? "Each filter asks a photon a yes-or-no question, and a yes leaves it polarised along that filter. Here every chance is a half, so ½ · ½ · ½ = ⅛ of the photons arrive, each of them whole."
      : "A filter keeps the part of the field along its own axis. The middle one makes light at 45°, and that has a part along the last filter. So $\\tfrac12 \\cdot \\tfrac12 \\cdot \\tfrac12 = \\tfrac18$ of the power gets through, where without the middle filter there was none.";
  }
  if (none(out)) return `By the time the light gets to the last filter it is polarised across that filter's axis, so ${photons ? "no photon gets" : "nothing is let"} through.`;
  if (!row.some(isFilter)) return `Wave plates turn the polarisation and take nothing away, so all the ${photons ? "photons arrive" : "light arrives"}. ${two(p) ? "The two buckets show what they did." : "It takes a filter behind them, or a beam splitter, to see that they did anything."}`;
  if (!row.every(isFilter)) {
    return photons
      ? "A wave plate stops no photon. It turns the state, and with that the chance at what comes next."
      : "A wave plate holds back the part of the field along its slow axis, and takes no power away. That turns the light's direction or makes it go round, and so changes what a filter or a beam splitter after it does.";
  }
  const but = flawless ? "" : " These filters are not perfect, so the numbers differ from that.";
  return (photons
    ? "A photon is never cut in parts. At each filter it goes on whole or is gone, with the chance $\\cos^2$ of the angle between its polarisation and the filter, and a yes leaves it polarised along that filter."
    : "Each filter keeps the part of the field along its own axis: $\\cos$ of the angle in the field, and $\\cos^2$ in the power. That is Malus's law, and the light goes on polarised along the filter.") + but;
}

// --- hands ---------------------------------------------------------------------------------------------------------------------------
/** The place of a point on the plane of a piece, across and up, against its radius. */
function planeAt({ eye, middle }, x, p) {
  const [px, py] = eye.put([x - middle, 0, 0]);
  const side = Math.abs(eye.right[1]) < 0.3 ? (eye.right[1] < 0 ? -0.3 : 0.3) : eye.right[1];
  const y = (p.x - px) / (eye.radius * side);
  return [y, ((py - p.y) / eye.radius - y * eye.up[1]) / eye.up[2]];
}
const reached = (scene, p) => {
  const near = scene.eye.back[0] < 0 ? scene.spots : [...scene.spots].reverse();
  return near.find((it) => it.i !== null && Math.hypot(...planeAt(scene, it.x, p)) < ({ none: 0.6, splitter: 0.75 }[it.kind] ?? 1.2) * (p.touch ? 1.1 : 1))?.i ?? null;
};
const chipAt = (scene, { x, y }) => scene.chips.find(({ box: [a, b, wide, high] }) => x >= a && x <= a + wide && y >= b && y <= b + high)?.i ?? null;
const onBall = ({ ball: { centre, radius } }, { x, y }) => Math.hypot(x - centre[0], y - centre[1]) < radius;
const next = (p, i) => KINDS[(KINDS.findIndex(([kind]) => kind === p[`piece${i}`]) + 1) % KINDS.length][0];
const angleIn = (scene, i, p) => {
  const [a, b] = planeAt(scene, scene.spots.find((it) => it.i === i).x, p);
  return Math.hypot(a, b) < 0.12 ? null : (Math.atan2(b, a) * 180) / Math.PI;
};

function draggedBall({ keep }, p) {
  const { x, y } = keep.turning;
  const was = keep.ball ?? BALL;
  keep.ball = { yaw: was.yaw - 0.011 * (p.x - x), pitch: Math.min(Math.max(was.pitch + 0.011 * (p.y - y), -1.4), 1.4) };
  keep.turning = { x: p.x, y: p.y };
}

/** A press on a piece takes hold of it, one on its name changes what it is, and one on an empty place puts a filter there. On the ball a drag turns the ball, and anywhere else the view. */
const hand = {
  down(p, { params, keep }, view) {
    const { scene } = keep;
    if (!scene) return false;
    if (onBall(scene, p)) {
      keep.turning = { x: p.x, y: p.y };
      return true;
    }
    const i = reached(scene, p);
    const chip = i === null ? chipAt(scene, p) : null;
    if (chip !== null) view.set(chip === SPLITTER ? { detector: two(params) ? "one" : "two" } : { [`piece${chip}`]: next(params, chip) });
    if (i === null) return chip !== null;
    delete keep.pick;
    if (params[`piece${i}`] === "none") {
      view.set({ [`piece${i}`]: "filter" });
      return true;
    }
    keep.held = { i, start: params[angleOf(i)], round: 0, last: angleIn(scene, i, p) };
    return true;
  },
  move(p, state, view) {
    const { params, keep } = state;
    if (keep.turning) {
      draggedBall(state, p);
      return true;
    }
    const { held, scene } = keep;
    if (!held || !scene?.spots.some(({ i }) => i === held.i)) return false;
    const now = angleIn(scene, held.i, p);
    if (now === null) return false;
    held.round += ((((now - (held.last ?? now) + 180) % 360) + 360) % 360) - 180;
    held.last = now;
    if (!held.moved && Math.abs(held.round) < STEP) return false;
    held.moved = true;
    const to = turned(STEP * Math.round((held.start + held.round) / STEP));
    if (to !== params[angleOf(held.i)]) view.set({ [angleOf(held.i)]: to, swept: held.i });
    return true;
  },
  up(p, { keep }) {
    delete keep.held;
    delete keep.turning;
    keep.over = p.touch || !keep.scene ? null : reached(keep.scene, p);
    return true;
  },
  cancel(p, { keep }) {
    delete keep.held;
    delete keep.turning;
    keep.over = null;
    return true;
  },
  over(p, { keep }) {
    const { scene } = keep;
    const i = scene && !onBall(scene, p) ? reached(scene, p) : null;
    const chip = scene && i === null ? chipAt(scene, p) : null;
    if (i === (keep.over ?? null) && chip === (keep.chip ?? null)) return false;
    [keep.over, keep.chip] = [i, chip];
    return true;
  },
  leave(p, { keep }) {
    if (keep.pick === undefined && (keep.over ?? null) === null && (keep.chip ?? null) === null) return false;
    delete keep.pick;
    [keep.over, keep.chip] = [null, null];
    return true;
  },
  key(name, { params, keep }, view) {
    const i = (own(params) && all.includes(+name)) || (two(params) && +name === SPLITTER) ? +name : 0;
    const by = { ArrowLeft: 1, ArrowRight: -1 }[name]; // the left one goes anticlockwise
    if (i > 0) keep.pick = i;
    else if (keep.pick === undefined) return false;
    else if (name === "Escape") delete keep.pick;
    else if (name === "Enter") view.set(keep.pick === SPLITTER ? { detector: "one" } : { [`piece${keep.pick}`]: next(params, keep.pick) });
    else if (by && params[`piece${keep.pick}`] !== "none") view.set({ [angleOf(keep.pick)]: turned(STEP * Math.round(params[angleOf(keep.pick)] / STEP + by)), swept: keep.pick });
    else return false;
    return true;
  },
};

// --- the lab -------------------------------------------------------------------------------------------------------------------------
const bench = (...pieces) => Object.assign({ row: "own" }, ...all.map((i) => {
  const [kind, angle] = pieces[i - 1] ?? ["none"];
  return { [`piece${i}`]: kind, ...(angle === undefined ? {} : { [`angle${i}`]: angle }) };
}));
const place = (i, [kind, angle]) => ({
  [`piece${i}`]: choice("What stands here", KINDS, kind, { group: `p${i}`, off: (p) => !own(p) }),
  [`angle${i}`]: range((p) => (p[`piece${i}`] === "filter" ? "Angle of its axis" : "Angle of its fast axis"), [0, 180, 0.5], angle, { group: `p${i}`, text: degrees, off: (p) => !own(p), when: (p) => p[`piece${i}`] !== "none" }),
});

export default define({
  name: "polarisers",
  title: "Three polarisers",
  line: "Two crossed filters stop all light. A third one between them lets some through again.",
  thumb: { from: 0, to: 3 * TURN, seconds: 3 * TURN, fade: 0, width: 560 },
  shape: "full",
  backends: ["js"],
  groups: [["light", "Light"], ...all.map((i) => [`p${i}`, String(i)]), ["end", "Detector"]],
  params: {
    light: choice("The light is", [["wave", "A bright beam"], ["photons", "Single photons"]], "wave", { group: "light" }),
    row: choice("In the row", [["own", "Up to five pieces"], ["steps", "Many small steps"]], "own", { group: "light" }),
    steps: range("Filters between the first and the last", [0, TRIED, 1], 8, { group: "light", when: (p) => !own(p) }),
    source: choice("It starts out", [["plain", "Unpolarised"], ["linear", "At an angle"], ["left", "Circular ↺"], ["right", "Circular ↻"]], "plain", { group: "light" }),
    aim: range("Angle it starts at", [0, 180, 0.5], 0, { group: "light", text: degrees, when: (p) => p.source === "linear" }),
    rate: choice("Photons each second", [[0.4, "One in the row at a time"], [2, "2"], [10, "10"], [100, "100"], [4000, "4,000"]], 2, { group: "light", when: single, note: "With more of them the picture runs faster too, so that you can see the difference. Real light is as fast at any rate." }),
    ...place(1, ["filter", 0]),
    ...place(2, ["filter", 45]),
    ...place(3, ["filter", 90]),
    ...place(4, ["none", 0]),
    ...place(5, ["none", 0]),
    detector: choice("At the end", [["one", "One bucket"], ["two", "A beam splitter and two buckets"]], "one", { group: "end", note: "A bucket detector counts whatever comes in, of any polarisation. A polarising beam splitter sorts the light first and absorbs none." }),
    split: range("Angle that goes ahead", [0, 180, 0.5], 90, { group: "end", text: degrees, when: two, note: "What is polarised across it goes aside. The arm turns with the splitter." }),
    swept: choice("The curve is for turning", [...all.map((i) => [i, String(i)]), [SPLITTER, "Splitter"]], 2, { advanced: true, when: own, note: "A piece that is turned by hand in the picture is picked by itself." }),
    passes: range("A filter lets through, along its axis", [50, 100, 1], 100, { advanced: true, text: (v) => `${Math.round(v)}%`, note: "Of the power. Plastic sheets manage about 80%, a calcite prism more than 90%." }),
    leaks: range("A filter lets through, across its axis", [0, 10, 0.1], 0, { advanced: true, text: (v) => `${+v.toFixed(1)}%`, note: "With any leak two crossed filters are never quite dark, and unpolarised light comes out of one only partly polarised: its point lies inside the sphere." }),
    delay: range("What the plates delay, against what they should", [0.5, 1.5, 0.05], 1, { advanced: true, text: (v) => `${+v.toFixed(2)}×`, note: "A plate is right for one colour of light only. For light of a shorter wave it delays by more, for a longer one by less." }),
  },
  presets: {
    "Two crossed filters": bench(["filter", 0], null, ["filter", 90]),
    "A third one between them": bench(["filter", 0], ["filter", 45], ["filter", 90]),
    "Many small steps": { row: "steps", steps: 12 },
    "A half-wave plate instead": bench(["filter", 0], ["half", 45], ["filter", 90]),
    "Light that goes round": bench(["filter", 0], ["quarter", 45], ["filter", 90]),
    "Round, and back again": bench(["filter", 0], ["quarter", 45], ["quarter", 135], ["filter", 90]),
    "Two buckets, steered by a plate": { ...bench(["filter", 0], ["half", 22.5]), detector: "two", split: 90, swept: 2 },
  },
  modes: "light",
  buttons: [
    { label: "Take the second out", set: (p) => (p.piece2 === "none" ? {} : { piece2: "none" }), when: (p) => own(p) && p.piece2 !== "none" },
    { label: "Put a filter between", main: true, set: () => ({ piece2: "filter" }), when: (p) => own(p) && p.piece2 === "none" },
  ],
  clock: { unit: "s", step: 0.1, pace: () => 1 },
  still: (p) => (single(p) ? 4000 / p.rate + look(p.rate).flight + 0.7 : 0.2),
  simulate: (p, more) => new Bench(p, more),
  readings: ({ share: expected, n, through, measured, error, both, seen }, p) => ({
    share: expected,
    ...(both ? { ahead: seen[0].share, aside: seen[1].share } : {}),
    ...(single(p) ? { n, through, measured, error, ...(both ? { "counted ahead": seen[0].count, "counted aside": seen[1].count } : {}) } : {}),
  }),

  pictures: {
    stage: canvas(draw, {
      home: (aspect) => (aspect < 1 ? { yaw: 0.92, pitch: 0.15 } : { yaw: 0.72, pitch: 0.24 }),
      low: -0.3,
      high: 1.2,
      hand,
      hint: "Drag a filter to turn it, or the ball to see it from another side.",
      label: "A lamp sends light through a row of round filters and wave plates to a detector. The light is drawn as a wave that each filter makes smaller, or as single photons that go on whole or stop. Beside it, a ball on which each state of polarisation is a point. Arrow keys turn the view. Press 1 to 5 to take hold of a piece, or 6 for the beam splitter: the left and right arrow keys then turn it, Enter changes what it is, and Escape lets go.",
    }),
    chart: canvas(chart, { label: "The share of the light that gets through, against the angle of one piece or the number of filters" }),
  },

  sound: {
    says: "With single photons, each one that is drawn ticks when it reaches the detector, always equally loud, because a click is a whole photon or nothing. With a beam splitter the bucket aside ticks lower. Those that a filter stops are silent, and so is a bright beam.",
    hear: ({ frame, params, t }, was) => (single(params) ? frame.latest.flatMap(({ at, stop, way, flight, size }) => {
      const end = at + flight;
      return stop !== null || end <= was.t || end > t ? [] : [{ body: "tick", pitch: way ? 600 : 900, seconds: 0.12, loud: 0.3 * size, side: way ? -0.5 : 0.5, t: end }];
    }) : []),
  },
  words: [
    STORY,
    "The shares are the same in both pictures, and Maxwell's equations explain all of them. So three filters by themselves do not prove quantum mechanics, though that is often said. Photons are needed for something else: a photon arrives whole or not at all, and never an eighth of one.",
  ],
  tell: (frame, p) => {
    const { share: expected, n, passed, measured, error, states, both, seen } = frame;
    const row = rowOf(p);
    const photons = single(p);
    // Names and lines of one length whatever the angles and the counts are, so that nothing moves up or down while a hand turns a piece.
    const name = ({ i, kind }) => `After ${kind === "filter" ? "filter" : "plate"} ${i}`;
    const left = (k) => (photons ? count(passed[k]) : percent(states[k + 1][0]));
    const counted = [
      ...(both ? [["Ahead", photons ? count(seen[0].count) : percent(seen[0].share)], ["Aside", photons ? count(seen[1].count) : percent(seen[1].share)]] : []),
      ...(photons ? [["Photons", count(n)], ...(both ? [["Expect ahead", percent(seen[0].share)], ["Expect aside", percent(seen[1].share)]] : [["Expected", percent(expected)], ["Error so far", n > 9 ? `± ${(100 * error).toFixed(1)}%` : "–"]])] : []),
    ];
    return {
      story: story(p, frame),
      figure: photons ? [n > 9 ? percent(measured) : "–", "of photons got through"] : [percent(expected), "of the light gets through"],
      key: frame.curve ? `${frame.curve.of === "steps" ? "Against the number of filters in between" : `What turning ${frame.curve.i === SPLITTER ? "the splitter" : `piece ${frame.curve.i}`} would do`}${both ? ", ahead and aside" : ""}. ${photons ? `${both ? "Lines" : "Line"}: expected. ${both ? "Dots: counted so far, with their errors." : "Dot: counted so far, with its error."}` : `${both ? "Dots" : "Dot"}: as it is now.`}` : "",
      rows: [
        ...(own(p) ? row.map((it, k) => [name(it), left(k)]) : [["Filters", String(row.length)], ["Each step", degrees(90 / (p.steps + 1))], ["After the first", left(0)], ["After the last", left(row.length - 1)]]),
        ...counted,
      ],
    };
  },
  notes: [
    ["What Maxwell explains", "Every share in this lab. A filter lets the part of the electric field along its axis through and absorbs the part across it. At an angle θ the part along it is $\\cos \\theta$ of the field, and the power goes as its square: $\\cos^2\\theta$, Malus's law of 1809. Unpolarised light has every direction equally, and the mean of $\\cos^2\\theta$ is a half. Nothing in the row of three filters is a surprise for a wave."],
    ["What needs photons", "That light comes in portions that no filter divides. Send one photon, and it is found behind the filter whole or not at all, with $\\cos^2\\theta$ as the chance. Even a click alone is not proof, since a detector made of atoms would click in a classical wave too. The proof came in 1986, when Grangier, Roger and Aspect sent single photons on a half-silvered mirror: the detectors behind its two sides almost never clicked together, as a wave that divides would make them do. The photons here are ideal ones of that kind."],
    ["What the middle filter shows in any case", "That a filter is no sieve. A sieve picks out what was there before, and one more sieve never lets more through. The middle filter changes the light: what comes out is polarised along it, whatever went in. In the photon picture that is a measurement that leaves its answer behind as the new state. The lab “Stern–Gerlach” shows the same with spins, where “Scramble it” is the middle filter. An angle between magnets there counts half as much: 90° does what 45° does here."],
    ["What no wave can explain", "Two photons that share one state, each with a filter of its own far from the other. How often they agree is more than Maxwell's waves, or any answers fixed in advance, can give. The lab “Bell test” counts such pairs."],
    ["The wave plates", "A wave plate is a slice of crystal in which light that swings along one axis, the slow one, is held back against light along the other, the fast one. A half-wave plate holds it back by half a wave and mirrors the direction at the fast axis: light at φ comes out at $2\\theta - \\varphi$. A quarter-wave plate at 45° to the light makes the field go round in a circle, and then a filter lets half through at any angle. A plate changes the state and asks nothing, so it stops no photon, and what it did can be undone: try “Round, and back again”."],
    ["The two buckets", "A bucket detector takes in all the light and says how much, or that a photon came. It is blind to polarisation. A polarising beam splitter, two prisms with a thin coating between them, sorts the light for it: what is polarised one way goes ahead, and what is polarised across that goes aside. A filter says yes or loses the photon; here each answer has a bucket of its own, and no photon is lost. The two never click for the same photon. This is how laboratories measure polarisation, though most leave the splitter alone and turn the light instead, with a half-wave plate at half the angle."],
    ["The ball", "Every state of polarisation is a point on the Poincaré sphere. Round its equator are the directions, at its poles the two circular states, and unpolarised light is in the middle. For one photon the same ball is the Bloch sphere of its state. An angle there is twice the angle on the bench: 0° and 90°, which exclude each other, stand at opposite ends, and after 180° a filter is back where it was. A filter takes the state to the point of its own axis, dashed here. A plate turns the ball about its fast axis, along a full line."],
    ["Which way round", "↺ means that the field goes anticlockwise for someone who faces the light, and it is at the top of the ball. Such a photon carries the spin $+\\hbar$ along its flight, so particle physics calls it right-handed. Most books on optics call the same light left-handed. That is why this lab uses arrows and neither word."],
    ["Angles and lines", "Angles go anticlockwise from the horizontal for someone who faces the light, as this view does. The lines on a filter are the direction that it lets through. In a wire grid or a plastic sheet the wires or molecules run across that."],
    ["Colour", "Hue is the direction of the polarisation. Light at φ is made of the two circular states with a phase of $2\\varphi$ between them, and hue is that phase, as everywhere here. Circular light has no direction, so it is white, or black on a light page."],
    ["What is only drawn", "The wave is far too long, and its height is the field, so a quarter of the power is half the height. Unpolarised light has no fixed direction, and stands here as four faint waves at once. A photon is drawn as a short piece of wave of full height, however small its chance was to get so far. The dot in it says that it is one photon, not that anyone knows where it is. At each filter the lab draws by lot whether it goes on."],
  ],
});

// --- the scene ----------------------------------------------------------------------------------------------------------------------
const ARM = 1.9; // from the beam splitter to each of its two buckets
const FIRST = 2; // from the lamp to the first piece, whose radius is 1
const GAP = 2.2; // from one piece to the next
const FACE = 0.55; // half the side of each of two buckets
const CUBE = 0.42; // half the side of the beam splitter
const LENGTH = 1.1; // of the drawn wave
const HIGH = 0.86; // the field of the light as it starts out
/** Where everything stands along the light: the places that show, and the end. With hands there is an empty place to fill after the last piece. */
function layout(p, hands, small = false) {
  const AFTER = small ? (two(p) ? 2.9 : 2.3) : 1.7; // from the last piece to the detector, and further where the words have less room
  if (!own(p)) {
    const row = rowOf(p);
    const gap = Math.min(GAP, 9 / (row.length - 1));
    return { spots: row.map((it, k) => ({ ...it, k, x: FIRST + k * gap })), end: FIRST + (row.length - 1) * gap + AFTER };
  }
  const row = rowOf(p);
  const last = Math.max(0, ...row.map(({ i }) => i));
  const spots = hands ? all.slice(0, Math.min(last + 1, PLACES)).map((i) => row.find((it) => it.i === i) ?? { i, kind: "none" }) : row;
  return { spots: spots.map((it, slot) => ({ ...it, k: row.indexOf(it), x: FIRST + slot * GAP })), end: FIRST + Math.max(spots.length - 1, 0) * GAP + AFTER };
}
/** The colour of a state: the hue of its direction, and none for as far as it has no direction. */
function tint(theme, [s0, s1, s2]) {
  const much = s0 > 1e-12 ? Math.min(Math.hypot(s1, s2) / s0, 1) : 0;
  const grey = theme.light ? 0.02 : 0.78;
  const hue = phaseColour(s1, s2).map((v) => (theme.light ? 0.62 * v : v));
  return css(hue.map((v) => grey + (v - grey) * much));
}
const axisOf = (angle) => [Math.cos((angle * Math.PI) / 180), Math.sin((angle * Math.PI) / 180)];

function draw(c, state) {
  const { frame, params, angle, theme, w, h, hands, keep } = state;
  const [head, room] = [state.head ?? 0, state.room ?? 0];
  const small = w < 620;
  const stacked = w < 1.2 * h;
  const gutter = small ? 12 : Math.min(40, 0.03 * w);
  const [top, bottom] = [Math.max(head, 6) + 4, h - room - 8];
  const ball = stacked ? Math.min((bottom - top) * 0.16, w * 0.24) : Math.min((bottom - top) * 0.3, w * 0.1);
  const centre = stacked ? [w / 2, bottom - ball * 1.2 - 24] : [w - gutter - ball * 1.35, (top + bottom) / 2 + 4];
  const under = small ? 46 : 42; // room for the words below a piece
  const lines = 2 * (small ? 15.5 : 18) + 14; // for the words over the bucket aside
  const box = [gutter, top, stacked ? w - gutter : centre[0] - ball * 1.45, stacked ? centre[1] - ball * 1.35 - 24 : bottom];
  const { spots, end } = layout(params, hands, small);
  const last = two(params) ? end + ARM : end;
  const middle = last / 2;
  // The arm for the light that goes aside: along the direction that the splitter lets ahead, so that the field in it lies across both.
  const [ay, az] = axisOf(params.split);
  const aside = (x, y = 0, z = 0) => [end, (x - end) * ay + y, (x - end) * az + z];

  // Turned, and as large as the space allows with room for the words under each piece.
  const flat = new Globe(angle, [0, 0], 1);
  const rim = Array.from({ length: 16 }, (_, i) => [1.12 * Math.cos((i * Math.PI) / 8), 1.12 * Math.sin((i * Math.PI) / 8)]);
  const corners = two(params) ? [[-FACE, -FACE], [FACE, -FACE], [FACE, FACE], [-FACE, FACE]].flatMap(([p, q]) => [[last, p, q], [end + p, ...aside(last, -q * az, q * ay).slice(1)]]) : [];
  const seen = [[-0.35, 0, 0], ...corners, ...[...spots.map(({ x }) => x), end].flatMap((x) => rim.map(([y, z]) => [x, y, z]))].map(([x, y, z]) => flat.put([x - middle, y, z]));
  const [xs, ys] = [0, 1].map((k) => [Math.min(...seen.map((q) => q[k])), Math.max(...seen.map((q) => q[k]))]);
  const above = two(params) && flat.put(aside(last))[1] < flat.put([last, 0, 0])[1]; // its words where the other bucket's are not
  if (above) box[1] += lines;
  const scale = Math.min((box[2] - box[0]) / (xs[1] - xs[0]), (box[3] - box[1] - under) / (ys[1] - ys[0]));
  const eye = new Globe(angle, [(box[0] + box[2]) / 2 - (scale * (xs[0] + xs[1])) / 2, (box[1] + box[3] - under) / 2 - (scale * (ys[0] + ys[1])) / 2], scale);
  const put = (x, y = 0, z = 0) => eye.put([x - middle, y, z]);
  const scene = { eye, middle, spots: two(params) ? [...spots, { i: SPLITTER, kind: "splitter", k: -1, x: end }] : spots, small, chips: [], ball: { centre, radius: ball } };

  const fields = [];
  frame.states.forEach((s, k) => fields.push(field(s, fields[k - 1], spots.find((it) => it.k === k - 1 && it.kind !== "none"))));
  const pieces = spots.filter(({ kind }) => kind !== "none");
  const edges = [0, ...pieces.map(({ x }) => x), end];
  const parts = [];
  edges.slice(1).forEach((to, k) => {
    parts.push(() => stretch(c, state, { put, from: edges[k], to, s: frame.states[k], J: fields[k], last, goes: ({ stop }) => stop === null || stop >= k }));
    if (k < pieces.length) parts.push(() => pieceAt(c, state, pieces[k], { put, end: last, crowded: !own(params) && pieces.length > 8 }));
  });
  const buckets = [{ way: 0, at: (p, q) => put(last, p, q), seen: frame.seen[0] }];
  if (two(params)) {
    buckets.push({ way: 1, at: (p, q) => put(...aside(last, -q * az, q * ay).map((v, i) => v + (i ? 0 : p))), seen: frame.seen[1] });
    parts.push(() => splitter(c, state, { put, x: end, ay, az }));
    frame.both.forEach((s, way) => parts.push(() => stretch(c, state, {
      put: way ? (...at) => put(...aside(...at)) : put, from: end, to: last, s, J: field(s, fields.at(-1), { angle: params.split + 90 * way }), last, goes: (it) => it.stop === null && it.way === way,
    })));
  }
  if (hands) for (const it of spots.filter(({ kind }) => kind === "none")) parts.push(() => emptyAt(c, state, it, { put, scale }));
  for (const it of buckets) parts.push(() => bucket(c, state, it));
  polyline(c, [put(0), put(last)], theme.line, 1);
  if (two(params)) polyline(c, [put(end), put(...aside(last))], theme.line, 1);
  glow(c, ...put(0), small ? 16 : 26, theme);
  for (const part of eye.back[0] < 0 ? parts.reverse() : parts) part();
  lettering(c, state, { put, spots, end, last, buckets, above, scale, scene, eye });
  sphere(c, state, { centre, ball, stacked, small });
  if (hands) keep.scene = scene;
}

/** Some of the way: from one piece to the next, or from the beam splitter to a bucket. `s` is the light there, `J` its field and `goes` says whether a photon gets there. */
const stretch = (c, state, it) => (single(state.params) ? packets : beam)(c, state, it);

/** A stretch of the bright beam: its polarised part as one wave, with the field drawn out from the middle, and the rest as four at once. */
function beam(c, { theme, t, w }, { put, from, to, s, J: main }) {
  const polarised = degree(s);
  const wave = (J, x) => {
    const a = 2 * Math.PI * (x / LENGTH - t / TURN);
    return J.map(([re, im]) => HIGH * (re * Math.cos(a) - im * Math.sin(a)));
  };
  const steps = Math.max(6, Math.ceil((to - from) / LENGTH * 28));
  const line = (J) => Array.from({ length: steps + 1 }, (_, i) => from + ((to - from) * i) / steps).map((x) => put(x, ...wave(J, x)));
  const rest = Math.sqrt(Math.max(s[0] * (1 - polarised), 0));
  if (rest > 0.02) {
    [[0, 0], [45, 2.1], [90, 4], [135, 5.3]].forEach(([angle, phase]) => {
      const J = axisOf(angle).map((v) => [rest * v * Math.cos(phase), rest * v * Math.sin(phase)]);
      polyline(c, line(J), theme.veil(0.5), 1);
    });
  }
  if (polarised * s[0] < 1e-5) return;
  const colour = tint(theme, s);
  c.save();
  c.globalAlpha = 0.45;
  for (let i = Math.ceil((from * 10) / LENGTH + 1e-9); (i * LENGTH) / 10 < to; i++) {
    const x = (i * LENGTH) / 10;
    polyline(c, [put(x), put(x, ...wave(main, x))], colour, 1);
  }
  c.restore();
  polyline(c, line(main), colour, w < 620 ? 1.6 : 2.4);
}

/** The photons that are in one stretch: short waves of full height, each with the polarisation that it has there. */
function packets(c, { frame, theme, t, w }, { put, from, to, s, J: main, last, goes }) {
  for (const it of frame.latest) {
    const small = it.size;
    const x = ((t - it.at) / it.flight) * last;
    if (x < from || x >= to || !goes(it)) continue;
    const size = Math.sqrt(Math.max(s[0] * degree(s), 1e-30));
    const shape = (J) => Array.from({ length: 61 }, (_, i) => {
      const d = small * (-0.9 + 0.03 * i);
      const a = (2 * Math.PI * d) / (0.5 * small);
      const high = HIGH * small * Math.exp(-((d / (0.36 * small)) ** 2));
      return put(x + d, ...J.map(([re, im]) => high * (re * Math.cos(a) - im * Math.sin(a))));
    });
    const polarised = degree(s);
    if (polarised < 0.99) for (const angle of [0, 45, 90, 135]) polyline(c, shape(axisOf(angle).map((v) => [v * Math.sqrt(1 - polarised), 0])), theme.veil(0.55), 1);
    if (polarised > 0.01) polyline(c, shape(main.map((z) => z.map((v) => (v / size) * Math.sqrt(polarised)))), tint(theme, s), w < 620 ? 1.6 : 2.2);
    disc(c, ...put(x), (w < 620 ? 3 : 4.5) * small, theme.strong);
  }
}

const RIM = Array.from({ length: 49 }, (_, i) => [Math.cos((i * Math.PI) / 24), Math.sin((i * Math.PI) / 24)]);
function pieceAt(c, { frame, params, theme, t, hands, keep }, it, { put, end, crowded }) {
  const { x, kind, angle, k } = it;
  const [a, b] = axisOf(angle);
  const colour = tint(theme, [1, ...axisOf(2 * angle), 0]);
  const hot = hands && it.i !== null && (keep.held?.i ?? keep.over ?? keep.pick) === it.i;
  const at = (p, q) => put(x, p * a - q * b, p * b + q * a); // p along the axis, q across it
  const ring = RIM.map(([p, q]) => at(p, q));
  c.beginPath();
  ring.forEach((q, i) => c[i ? "lineTo" : "moveTo"](...q));
  c.closePath();
  c.fillStyle = theme.sheer(crowded ? 0.12 : 0.42);
  c.fill();
  c.fillStyle = theme.veil(kind === "filter" ? 0.04 : 0.13);
  c.fill();
  c.save();
  if (kind === "filter") {
    c.globalAlpha = crowded ? 0.3 : 0.5;
    const lines = crowded ? 2 : 5;
    for (let i = -lines; i <= lines; i++) {
      const q = (0.92 * i) / (lines + 0.5);
      const reach = Math.sqrt(1 - q * q);
      polyline(c, [at(-reach, q), at(reach, q)], colour, 1);
    }
  } else {
    polyline(c, [at(0, -1), at(0, 1)], theme.veil(0.5), 1, [3, 5]); // the slow axis
    polyline(c, [at(-1, 0), at(1, 0)], colour, 2.5);
  }
  c.restore();
  polyline(c, ring, hot ? theme.strong : theme.veil(crowded ? 0.35 : 0.7), hot ? 2.2 : 1.4);
  if (!crowded) {
    for (const way of [1, -1]) polyline(c, [at(way * 0.86, 0.07), at(way, 0), at(way * 0.86, -0.07)], colour, 2);
    if (hands && it.i !== null) disc(c, ...at(1.12, 0), hot ? 7 : 5, hot ? theme.strong : theme.paper, theme.strong, 1.5);
  }
  if (!single(params)) return;
  for (const { at: sent, stop, flight } of frame.latest) { // where a photon has just ended
    const age = t - sent - (x / end) * flight;
    if (stop === k && age >= 0 && age < 0.45) {
      const r = 0.25 + 1.1 * age;
      polyline(c, RIM.map(([p, q]) => at(r * p, r * q)), theme.veil(0.9 * (1 - age / 0.45)), 3);
    }
  }
}
function emptyAt(c, { theme, keep }, { x, i }, { put, scale }) {
  const hot = keep.over === i || keep.pick === i;
  polyline(c, RIM.map(([p, q]) => put(x, 0.42 * p, 0.42 * q)), hot ? theme.strong : theme.rule, 1.2, [3, 4]);
  const [px, py] = put(x);
  const r = Math.min(0.16 * scale, 9);
  for (const [dx, dy] of [[r, 0], [0, r]]) polyline(c, [[px - dx, py - dy], [px + dx, py + dy]], hot ? theme.strong : theme.soft, 2);
}
/** The cube of two prisms, turned with the direction that it lets ahead. The coating between them sends the rest aside. */
function splitter(c, { params, theme, hands, keep }, { put, x, ay, az }) {
  const hot = hands && (keep.held?.i ?? keep.over ?? keep.pick) === SPLITTER;
  const at = (p, q, r) => put(x + CUBE * p, CUBE * (q * ay - r * az), CUBE * (q * az + r * ay)); // along the light, along the arm and across both
  const coating = [at(-1, -1, -1), at(1, 1, -1), at(1, 1, 1), at(-1, -1, 1)];
  c.beginPath();
  coating.forEach((q, i) => c[i ? "lineTo" : "moveTo"](...q));
  c.closePath();
  c.fillStyle = theme.veil(0.16);
  c.fill();
  polyline(c, [...coating, coating[0]], theme.veil(0.5), 1);
  const line = hot ? theme.strong : theme.veil(0.7);
  for (const r of [-1, 1]) polyline(c, [at(-1, -1, r), at(1, -1, r), at(1, 1, r), at(-1, 1, r), at(-1, -1, r)], line, hot ? 2 : 1.3);
  for (const [p, q] of [[-1, -1], [1, -1], [1, 1], [-1, 1]]) polyline(c, [at(p, q, -1), at(p, q, 1)], line, hot ? 2 : 1.3);
  if (hands) disc(c, ...at(0, -1.25, 0), hot ? 7 : 5, hot ? theme.strong : theme.paper, theme.strong, 1.5); // to turn it by
}
/** A bucket detector, brighter the more light it gets, or lit for a moment by each photon. */
function bucket(c, { frame, params, theme, t }, { way, at, seen }) {
  const side = two(params) ? FACE : 0.8;
  const face = [[-1, -1], [1, -1], [1, 1], [-1, 1], [-1, -1]].map(([p, q]) => at(side * p, side * q));
  const clicked = Math.max(0, ...frame.latest.filter((it) => it.stop === null && it.way === way).map((it) => t - it.at - it.flight).filter((age) => age >= 0).map((age) => 1 - age / 0.35));
  c.beginPath();
  face.forEach((q, i) => c[i ? "lineTo" : "moveTo"](...q));
  c.closePath();
  c.fillStyle = theme.sheer(0.55);
  c.fill();
  c.fillStyle = theme.veil(0.06 + 0.9 * (single(params) ? clicked : seen.share));
  c.fill();
  polyline(c, face, theme.strong, 2);
}

function lettering(c, { frame, params, theme, hands, keep, w }, { put, spots, end, last, buckets, above, scale, scene, eye }) {
  const { small } = scene;
  const size = small ? 11.5 : 14;
  const photons = single(params);
  const below = (x, reach) => {
    const [px, py] = put(x);
    return [px, py + reach * scale * Math.cos(Math.asin(Math.min(Math.abs(eye.back[2]), 1))) + (small ? 16 : 20)];
  };
  const write = ([x, y], lines) => lines.forEach(([text, style], i) => {
    c.font = `${i ? "" : "600 "}${size}px ${SANS}`;
    c.fillStyle = style;
    c.fillText(text, x, y + i * (size + 4));
  });
  /** A name that can be pressed. */
  const chip = (i, name, [x, y]) => {
    c.font = `600 ${size}px ${SANS}`;
    const wide = Math.max(c.measureText(name).width + 14, 44);
    const box = [x - wide / 2, y - size - 5, wide, size + 13];
    scene.chips.push({ i, box });
    if (keep.chip !== i) return;
    c.strokeStyle = theme.strong;
    c.lineWidth = 1;
    c.strokeRect(...box);
  };
  c.textAlign = "center";
  c.textBaseline = "alphabetic";
  const left = (k) => (photons ? count(frame.passed[k]) : percent(frame.states[k + 1][0])) + (small ? "" : photons ? " pass" : " left");
  if (own(params)) {
    for (const it of spots) {
      const [x, y] = below(it.x, it.kind === "none" && !small ? 0.45 : 1.12);
      if (it.kind === "none") {
        write([x, y], [[small ? "Add" : "Add one", theme.soft]]);
        continue;
      }
      const name = small ? SHORT[it.kind].split(" ")[0] : `${SHORT[it.kind]} ${degrees(it.angle)}`;
      write([x, y], [[name, theme.ink], ...(small ? [[degrees(it.angle), theme.ink]] : []), [left(it.k), theme.soft]]);
      if (!hands) continue;
      chip(it.i, name, [x, y]);
    }
  } else {
    const ends = [spots[0], spots.at(-1)];
    ends.forEach((it) => write(below(it.x, 1.12), [[`Filter ${degrees(it.angle)}`, theme.ink], [left(it.k), theme.soft]]));
  }
  const says = ({ share: expected, count: k }) => (!photons ? [percent(expected)] : small ? [count(k), `of ${count(frame.n)}`] : [`${count(k)} of ${count(frame.n)}`]).map((it) => [it, theme.strong]);
  const name = two(params) ? (small ? "Split" : "Splitter") : "Detector";
  const spot = below(end, two(params) ? 0.8 : 0.95);
  write(spot, [[name, theme.ink], ...(two(params) ? [] : says(frame.seen[0]))]);
  if (hands) chip(SPLITTER, name, spot);
  if (two(params)) {
    write(below(last, 0.65), [[degrees(params.split), theme.ink], ...says(frame.seen[0])]);
    const words = [[degrees(turned(params.split + 90)), theme.ink], ...says(frame.seen[1])];
    const rim = [[-1, -1], [1, -1], [1, 1], [-1, 1]].map(([p, q]) => buckets[1].at(FACE * p, FACE * q)[1]);
    write([buckets[1].at(0, 0)[0], above ? Math.min(...rim) - 10 - (words.length - 1) * (size + 4) : Math.max(...rim) + (small ? 16 : 20)], words);
  }
  const [x, y] = below(0, 0.95);
  write([x, y], [[photons ? "Photons" : "Lamp", theme.soft]]);
  c.textAlign = "left";
}

// The ball of all states, with the way that this light takes on it.
const BALL = { yaw: 2.45, pitch: 0.32 };
function sphere(c, { frame, params, theme, keep, ratio, w }, { centre: [x, y], ball, small }) {
  const globe = new Globe(keep.ball ?? BALL, [x, y], ball);
  globe.skin(c, { theme, keep: (keep.skin ??= {}), key: "polarisation", most: 300 * Math.min(ratio ?? 1, 1.5) });
  globe.circles(c, theme);
  globe.letters(c, theme, [["0°", [1, 0, 0], 1.3], ["45°", [0, 1, 0], 1.3], ["90°", [-1, 0, 0], 1.32], ["135°", [0, -1, 0], 1.32], ["↺", [0, 0, 1], 1.16], ["↻", [0, 0, -1], 1.18]], small ? 13 : 16);
  const { states } = frame;
  const point = (s) => (s[0] > 1e-12 ? s.slice(1).map((v) => v / s[0]) : null);
  const row = rowOf(params);
  const points = states.map(point);
  row.forEach((piece, k) => {
    const [from, to] = [points[k], points[k + 1]];
    if (!from || !to) return;
    if (piece.kind === "filter") return polyline(c, [globe.put(from), globe.put(to)], theme.strong, 1.5, [4, 4]);
    const n = 40;
    polyline(c, Array.from({ length: n + 1 }, (_, i) => globe.put(plate([1, ...from], { angle: piece.angle, delay: (piece.delay * i) / n }).slice(1))), theme.strong, 2);
  });
  if (two(params)) { // the two states that the beam splitter tells apart, at opposite ends
    const ends = [0, 90].map((more) => light("linear", params.split + more).slice(1));
    polyline(c, ends.map((p) => globe.put(p)), theme.strong, 1.5, [1, 4]);
    for (const p of ends) disc(c, ...globe.put(p), small ? 4 : 5, theme.paper, theme.strong, 2);
  }
  points.forEach((p, k) => p && disc(c, ...globe.put(p), small || !own(params) ? 3 : 4, globe.near(p) ? theme.strong : theme.soft, theme.paper, 1));
  const last = points.findLast(Boolean);
  if (last && Math.hypot(...last) > 0.02) polyline(c, [[x, y], globe.put(last)], theme.strong, 2.5);
  if (last) disc(c, ...globe.put(last), small ? 6 : 7.5, tint(theme, [1, ...last]), theme.strong, 2);
  c.font = `${small ? 12 : 13}px ${SANS}`;
  c.textAlign = "center";
  c.textBaseline = "alphabetic";
  c.fillStyle = theme.soft;
  const words = ["45° on the bench is 90° here", "45° there is 90° here"].find((it) => c.measureText(it).width < 2 * Math.min(w - x - 2, 1.6 * ball));
  if (words) c.fillText(words, x, y + ball * 1.2 + (small ? 18 : 26));
  c.textAlign = "left";
}

function chart(c, { frame: { curve, seen, both, n }, params, theme, w, h }) {
  if (!curve) return;
  const [left, right, top, bottom] = [42, w - 10, 8, h - 34];
  const steps = curve.of === "steps";
  const counted = single(params) && n > 9;
  const most = Math.max(...curve.points.flatMap(([, ...shares]) => shares), ...(counted ? seen.map(({ measured, error }) => Math.min(measured + error, 0.98)) : []), 0.02); // the first few photons can be far from the curve
  const high = [0.05, 0.1, 0.15, 0.2, 0.25, 0.3, 0.5, 0.75, 1].find((v) => v >= most * 1.02) ?? 1;
  const [x, y] = [(v) => left + (v / (steps ? TRIED : 180)) * (right - left), (v) => bottom - (v / high) * (bottom - top)];
  axes(c, theme, [left, top, right - left, bottom - top], {
    bottom: { at: x, ticks: steps ? even(0, TRIED, 5) : [0, 45, 90, 135, 180].map((v) => [v, `${v}°`]), name: steps ? "filters in between" : curve.i === SPLITTER ? "angle of the splitter" : `angle of piece ${curve.i}` },
    left: { at: y, ticks: even(0, high, 4).map(([v]) => [v, `${+(100 * v).toFixed(1)}%`]) },
  });
  curve.points[0].slice(1).forEach((_, way) => {
    const line = curve.points.map((q) => [x(q[0]), y(q[1 + way])]);
    const colour = both ? tint(theme, light("linear", params.split + 90 * way)) : theme.soft;
    if (steps) for (const q of line) disc(c, ...q, 2, colour);
    polyline(c, line, colour, steps ? 1 : 1.8);
  });
  seen.forEach(({ share: now, measured, error }, way) => {
    const colour = both ? tint(theme, light("linear", params.split + 90 * way)) : theme.strong;
    if (counted) {
      polyline(c, [[x(curve.at), y(Math.max(measured - error, 0))], [x(curve.at), y(Math.min(measured + error, high))]], theme.strong, 2);
      disc(c, x(curve.at), y(Math.min(measured, high)), 4, colour, both ? theme.strong : null);
    } else if (!single(params)) disc(c, x(curve.at), y(now), 5, colour, both ? theme.strong : null);
  });
}
