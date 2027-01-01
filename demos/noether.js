// The Noether lab: whatever can be done to everything alike without a difference keeps something. Four steps: a ball on a floor, two bodies that pull on each other, a planet, and the
// phase of an electron. Each has a symmetry to break and to mend, with the Lagrangian on top. What happens if each place is turned by itself is in the Symmetry lab.

import { STORY, choice, define, range } from "./kit/define.js";
import { signed } from "./kit/draw.js";
import { LAWS, Rolling, holds, lawIn } from "./parts/noether.js";
import * as ball from "./parts/noether-ball.js";
import * as orbit from "./parts/orbit.js";
import * as pairs from "./parts/pair-view.js";
import { Phases } from "./parts/phase-field.js";
import { only, steps } from "./parts/steps.js";
import * as two from "./parts/two-bodies.js";

const { hypot, round } = Math;
const [rolls, pair, planet, phase] = ["ball", "pair", "orbit", "phase"].map((name) => only(name));
const onBowl = (p) => rolls(p) && ball.bowl(p);
const inValley = (p) => rolls(p) && !ball.bowl(p);
const law = (p) => lawIn(p.symmetry);
const places = (v) => v.toFixed(2);
const KEY = "Blue is what is kept and orange what breaks it. These colours are no phases.";

const PAIR = {
  shift: ["Shift both alike and the spring is as long as before. So whatever one gets from the other, the other loses: action equals reaction. The two speeds swing about, and their sum, the blue arrow, stays.", "Now it matters where the two are on the table. What pulls on one no longer pulls back on the other, and the total momentum changes."],
  turn: ["Turn both about the middle and the spring is as long as before. It pulls along the line between them, which turns neither of them on balance. Each one's angular momentum may change, their sum does not.", "Now down is another way than up. The tilt turns the pair about the middle, by as much as its term gives."],
  push: ["Give both the same extra speed and the spring notices nothing. That is why the laws are the same in a train that runs evenly, and why the middle of the two goes straight on, whatever they do to each other.", "Something from outside pulls now, so the middle leaves its straight line."],
  wait: ["The spring is the same at any time. What it takes from the motion it gives back, and the sum, the energy, stays.", "The spring grows stronger and weaker by itself, so it does not give back what it took. The energy goes up and down."],
};
const PLANET = {
  turn: ["The star pulls alike from all sides. So the angular momentum stays, and the line to the planet sweeps out the same area in the same time: the bright wedges are all as large. Kepler saw this in 1609.", "The star is not round, so it matters which way things are turned. The wedges are no longer as large as each other."],
  wait: ["The star is the same at any time. Falling, the planet gains in motion what it loses in height, and the energy stays.", "The star grows heavier and lighter. Where the planet falls in is not what it climbs out of, and the energy changes."],
  hidden: ["This one cannot be seen: nothing is turned or shifted. Only a pull that falls off exactly as $1/r^2$ has it, and because of it the orbit closes and its arrow points one way for ever. The tip of the speed runs on a circle.", "The pull is no longer exactly $1/r^2$, and the orbit no longer closes: it turns, a little with each round. Mercury's does so too, and the part that Newton could not explain, 43 arcseconds in a century, was the first success of Einstein's gravity."],
};
const breaksOne = { pair: { shift: { hook: 0.8 }, turn: { lean: 0.12 }, push: { hook: 0.8 }, wait: { swell: 0.35 } }, orbit: { turn: { lopsided: 0.05 }, wait: { fades: 0.35 }, hidden: { extra: 0.03 } } };
const nothing = (names) => Object.fromEntries(names.map((name) => [name, 0]));

const fine = (p) => (rolls(p) ? holds(p, law(p)) : pair(p) ? two.holds(p) : planet(p) ? orbit.holds(p) : !p.pairs);
const breaking = (p) => (rolls(p) ? ball.breaking(p) : pair(p) ? breaksOne.pair[p.together] : planet(p) ? breaksOne.orbit[p.orbit] : { pairs: 0.55 });
const mending = (p) => (rolls(p) ? ball.mending(p) : pair(p) ? nothing(two.breaks[p.together]) : planet(p) ? nothing(orbit.breaks[p.orbit]) : { pairs: 0 });

const beside = (sheet, picture) => (c, state) => {
  const its = ball.lay(state);
  sheet(c, its.law, state.theme, state.frame);
  picture(c, its.floor, state.theme, state.frame);
  (state.frame.chapter === "pair" ? two : orbit).course(c, its.chart, state.theme, state.frame);
};
const STEPS = {
  ball: {
    simulate: (p) => new Rolling(p),
    draw: ball.draw,
    course: (c, box, theme, frame, { symmetry }) => ball.course(c, box, theme, frame, symmetry),
    hand: ball.hand,
    tell: ball.tell,
    readings: (frame) => ({ ...Object.fromEntries(LAWS.flatMap((id) => [[id, frame.quantity[id]], [`${id}Rate`, frame.rate[id]], [`${id}Kept`, Number(frame.seen.laws[id].kept.is)]])), x: frame.ball.x, y: frame.ball.y }),
  },
  pair: {
    simulate: (p) => new two.Pair(p),
    draw: beside(two.sheet, two.table),
    course: two.course,
    tell: ({ seen, quantity, R }) => ({
      story: PAIR[seen.way][seen.kept[seen.way].is ? 0 : 1],
      key: `${KEY} Grey arrows: the momentum of each. The thick one: both together, at their middle.`,
      rows: [["Total momentum", `(${quantity.shift.map((v) => signed(v, 3)).join(", ")}) kg m/s`], ["Angular momentum", `${signed(quantity.turn, 3)} J s`], ["Energy", `${quantity.wait.toFixed(3)} J`], ["Middle of the two", `(${R.map((v) => signed(v, 2)).join(", ")}) m`]],
    }),
    readings: ({ quantity, rate, seen }) => ({ momentum: quantity.shift[0], turning: quantity.turn, energy: quantity.wait, turningRate: rate.turn, energyRate: rate.wait, kept: Number(seen.kept[seen.way].is) }),
  },
  orbit: {
    simulate: (p) => new orbit.Orbit(p),
    draw: beside(orbit.sheet, orbit.sky),
    course: orbit.course,
    tell: ({ seen, quantity, e }) => ({
      story: PLANET[seen.way][seen.kept[seen.way].is ? 0 : 1],
      key: `${KEY} ${{ turn: "Bright wedges: the same stretch of time each.", wait: "Arrow: the planet's speed.", hidden: "Thick arrow: e, from the star towards the nearest point of the orbit. In the corner, the planet's speed from one fixed point." }[seen.way]}`,
      rows: [["Angular momentum", `${signed(quantity.turn, 4)} J s`], ["Energy", `${signed(quantity.wait, 4)} J`], ["Length of e, how long the orbit is", hypot(...e).toFixed(4)]],
    }),
    readings: ({ quantity, rate, seen }) => ({ turning: quantity.turn, energy: quantity.wait, points: quantity.hidden[0], turningRate: rate.turn, energyRate: rate.wait, kept: Number(seen.kept[seen.way].is) }),
  },
  phase: {
    simulate: (p) => new Phases(p),
    draw: pairs.draw,
    course: pairs.course,
    hand: pairs.hand,
    tell: (frame) => ({
      story: frame.seen.kept.is
        ? "An electron is a wave, and at each place it has a phase, like the hand of a clock. Turn all the hands by the same angle and nobody can tell: the copy goes on just as the electron does. What is kept for this is the amount of electron, and so its electric charge."
        : "Now a term of the equation minds which way the hands point. Electrons come out of nothing in pairs and go back, so the charge is not kept, and the turned copy goes its own way. No experiment has ever seen this happen.",
      key: `Colour and hands are the phase of the electron's wave. On the sheet and in the chart colours are no phases: ${KEY.replace("Blue", "blue").replace(" These colours are no phases.", "")}`,
      figure: [`${(100 * frame.apart).toFixed(frame.apart < 0.0995 ? 1 : 0)}%`, "of the copy is not where the electron is"],
      rows: [["Amount of electron", frame.number.toFixed(4)], ["Amount of its copy", frame.copy.toFixed(4)]],
    }),
    readings: ({ apart, rate, number, copy, seen }) => ({ apart, rate, number, copy, kept: Number(seen.kept.is) }),
  },
};

export default define({
  name: "noether",
  title: "Noether's lab",
  tab: "Noether",
  line: "Do something to everything alike. If nobody can tell, something is kept.",
  kind: "educational",
  backends: ["js"],
  thumb: { from: 1, to: 9, params: { chapter: "orbit", orbit: "hidden", extra: 0.03 }, width: 620 },
  params: {
    chapter: choice("What it is about", [["ball", "A ball"], ["pair", "Two bodies"], ["orbit", "A planet"], ["phase", "An electron"]], "ball"),
    symmetry: choice("What is done to it all", [["turn", "Turn"], ["shift", "Shift"], ["wait", "Wait"], ["both", "Two at once"]], "turn", {
      when: rolls, look: true, brings: (v) => ({ turn: { floor: "bowl" }, shift: { floor: "valley" }, both: { ...ball.none, ...ball.moving } }[v] ?? {}),
    }),
    floor: choice("The floor", [["bowl", "A round bowl"], ["valley", "A long valley"]], "bowl", { when: (p) => rolls(p) && ["wait", "both"].includes(p.symmetry) }),
    squash: range("Squash the bowl", [0, 0.5, 0.01], 0, { when: onBowl, text: places }),
    spin: range("Spin the squashed bowl", [0, 0.6, 0.01], 0, { when: onBowl, off: ({ squash }) => !squash, text: (v) => `${places(v)} rad/s` }),
    bumps: range("Bumps along the valley", [0, 0.5, 0.01], 0, { when: inValley, text: places }),
    travel: range("Send the bumps along", [0, 1, 0.01], 0, { when: inValley, off: ({ bumps }) => !bumps, text: (v) => `${places(v)} m/s` }),
    pulse: range("Let the floor breathe", [0, 0.6, 0.01], 0, { when: rolls, text: places }),
    tilt: range("Tilt the floor", [0, 0.4, 0.01], 0, { when: rolls, text: places }),
    together: choice("What is done to both", [["shift", "Shift"], ["turn", "Turn"], ["push", "Push"], ["wait", "Wait"]], "shift", { when: pair }),
    hook: range("Hook one to the table", [0, 1.5, 0.05], 0, { when: pair, text: (v) => `${places(v)} N/m` }),
    lean: range("Tilt the table", [0, 0.3, 0.01], 0, { when: pair, text: (v) => `${places(v)} m/s²` }),
    swell: range("Let the spring swell and shrink", [0, 0.6, 0.01], 0, { when: pair, text: places }),
    orbit: choice("The symmetry", [["turn", "Turn"], ["wait", "Wait"], ["hidden", "The hidden one"]], "hidden", { when: planet }),
    extra: range("A bit more pull close by", [0, 0.1, 0.005], 0, { when: planet, text: (v) => v.toFixed(3) }),
    lopsided: range("A star that is not round", [0, 0.08, 0.005], 0, { when: planet, text: (v) => v.toFixed(3) }),
    fades: range("A star that swells and shrinks", [0, 0.6, 0.01], 0, { when: planet, text: places }),
    turn: range("Turn the copy's phase by", [0, 360, 1], 120, { when: phase, text: (v) => `${round(v)}°` }),
    pairs: range("Pairs that come and go", [0, 0.7, 0.01], 0, { when: phase, text: places }),
    second: range("The second body's mass", [1, 4, 0.5], 2, { advanced: true, when: pair, text: (v) => `${v.toFixed(1)} kg`, note: "The first one weighs 1 kg. It starts anew with this." }),
    start: range("How fast they go round", [0.4, 1.6, 0.1], 1, { advanced: true, when: pair, text: (v) => `${v.toFixed(1)}×`, note: "It starts anew with this." }),
    long: range("How long the orbit is", [0, 0.7, 0.05], 0.5, { advanced: true, when: planet, text: places, note: "The eccentricity, 0 for a circle. It starts anew with this." }),
    steep: range("How steep the walls are", [0.6, 1.6, 0.05], 1, { advanced: true, when: rolls, text: places, note: "The $k$ of the Lagrangian, in $\\mathrm{J/m^2}$. The ball weighs 1 kg." }),
    rate: range("Breathing rate", [0.2, 2.5, 0.05], 1.4, { advanced: true, when: rolls, off: ({ pulse }) => !pulse, text: (v) => `${places(v)} rad/s`, note: "Near twice the ball's own rate, 2 rad/s to begin with, the breathing drives it higher and higher until it leaves the floor." }),
    wave: range("From bump to bump", [0.8, 4, 0.1], 2, { advanced: true, when: inValley, off: ({ bumps }) => !bumps, text: (v) => `${v.toFixed(1)} m` }),
    throw: range("Speed at the start", [0, 1.2, 0.05], 1, { advanced: true, when: only("ball", "phase"), text: (v) => `${places(v)}×`, note: "It starts anew with this." }),
  },
  modes: "chapter",
  oneRow: true,
  clock: { unit: "s", pace: ({ chapter }) => (chapter === "ball" ? 1.35 : chapter === "orbit" ? 1.6 : 1.1), step: 0.25 },
  still: 4,
  ...steps(STEPS, {
    label: "At the top a Lagrangian, term by term, with what a symmetry changes in each, and the law that follows. Below, what it is about: a ball on a floor, two bodies on a spring, a planet and its star, or an electron beside a copy with turned phases. Beside them the last seconds as a chart.",
    chart: "The kept quantity over the last seconds",
  }),
  buttons: [
    { label: "Break it", main: true, play: true, when: fine, set: breaking },
    { label: "Mend it", main: true, play: true, when: (p) => !fine(p), set: mending },
    { label: "New copy", act: "again", play: true, when: phase },
  ],
  words: [STORY, "Emmy Noether proved in 1918 that each continuous symmetry keeps something. Shifts keep momentum, turns angular momentum, waiting energy, and turning the phase of the electron its charge. Break the symmetry and the equation shows which term is guilty, and how fast the quantity goes."],
  leavesOut: "Friction and heat, with which none of these quantities would be kept for the moving thing alone. Bodies are points and slow against light. The electron's wave lives in two dimensions and has no spin.",
  notes: [
    ["The theorem", "Every continuous symmetry of an action comes with a quantity that is kept (E. Noether, Nachr. Ges. Wiss. Göttingen, 235, 1918). Her second theorem is about symmetries that can differ from place to place. The Symmetry lab goes on from there: such symmetries need a force."],
    ["Where the equations come from", "Nothing on the sheet is a stored picture. For the ball and for the electron the lab has the Lagrangian as symbols, works out what changes in each term, and adds it up. The words for the two bodies and the planet are written by hand, and the lab's tests compare each of them with how the quantity really changes in the motion."],
    ["Newton's third law", "It is the first law of the pair. The spring's energy depends only on how far apart the two are, so a shift changes nothing, and the two pulls have to cancel. For forces that travel, such as light, the field between carries momentum too and has to be counted."],
    ["An evenly moving train", "The extra speed changes the motion term, but only by a total time derivative, which moves into the quantity. What follows is that the middle goes evenly. With Einstein's relativity it is the same with other formulas, and mass is counted as energy."],
    ["The hidden symmetry", "The arrow $e$ is the Laplace–Runge–Lenz vector divided by $k$. For each bound orbit the symmetry is that of a sphere in four dimensions, SO(4). It is also why, in the simplest account of hydrogen, levels with the same $n$ have the same energy: Pauli found them this way in 1926, before Schrödinger's equation. What is mixed is places and speeds, so the first two terms change by long expressions that add up to a total time derivative, and the sheet leaves these out."],
    ["Mercury", "The extra pull here goes as $1/r^2$ in the energy, and turns the orbit hundreds of thousands of times more in each round than Einstein's gravity, which adds a term in $1/r^3$, does for Mercury. Both turn an orbit in the same way. Most of Mercury's turning comes from the other planets, and 43 arcseconds in a century are left for Einstein."],
    ["Electrons in pairs", "The term that breaks the phase is put in by hand. An electron can come into being only with a positron, whose charge is the opposite. What comes closest is a superconductor, where electrons come and go in pairs out of a condensate that this picture would not show. The wave is treated as an ordinary field, so the step shows the bookkeeping and no real material."],
    ["Any step, not just some", "A squashed bowl looks the same after half a turn, and bumps after a shift by one bump. Such steps are symmetries too, but not continuous ones, and the theorem gives no kept quantity for them."],
    ["How exact it is", "The ball, the two bodies and the planet move in steps of $1/120$, $1/240$ and $1/400$ s by Yoshida's fourth-order method, and keep what they should to about one part in 10⁸. The electron lives on 60 by 60 points, with $\\hbar = m = q = 1$, and its amount stays the same to rounding. While a setting changes, over 0.8 s, the grey band shows in the chart."],
  ],
});
