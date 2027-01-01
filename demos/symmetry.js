// The Symmetry lab: why there are forces. Somebody turns things by another amount at each place, and to make up for it a field has to appear. A lift gives gravity, the phase of an electron
// light, electron and neutrino the weak force, and the colours of a quark the strong one. Then the Higgs field that hides one of these symmetries, the symmetry of the kinds of quark by which
// people found the quarks, and all of the Standard Model on one map. What a symmetry of everything at once keeps is in the Noether lab.

import { STORY, choice, define, range } from "./kit/define.js";
import { signed } from "./kit/draw.js";
import * as eightfold from "./parts/eightfold.js";
import * as everything from "./parts/everything.js";
import { FAMILIES, foretold, okubo } from "./parts/families.js";
import * as hat from "./parts/hat.js";
import { Lift } from "./parts/lift.js";
import * as pairs from "./parts/pair-view.js";
import { Phases } from "./parts/phase-field.js";
import { particle } from "./parts/standard-model.js";
import { only, steps } from "./parts/steps.js";
import * as turned from "./parts/turned.js";

const { round } = Math;
const [view, local, weak, colour, hidden] = ["view", "local", "weak", "colour", "hidden"].map((name) => only(name));
const [family, model] = ["eightfold", "model"].map((name) => only(name));
const turning = only("weak", "colour");
const places = (v) => v.toFixed(2);
const KEY = "Blue is what is kept, orange what breaks it and green a field that was let in.";

const astray = (frame) => [`${(100 * frame.apart).toFixed(frame.apart < 0.0995 ? 1 : 0)}%`, "of the copy has gone astray"];
const STEPS = {
  view: {
    simulate: (p) => new Lift(p),
    draw: pairs.draw,
    course: pairs.course,
    hand: pairs.hand,
    tell: (frame) => ({
      story: frame.seen.kept.is
        ? "Let a field g into the equation that goes along with the lift, and the passenger gets it right again. To the one in the lift it is gravity. That nobody can tell the two apart is the idea from which Einstein's theory of gravity grew."
        : "The ball floats freely, and from outside its path is straight. Seen from a lift that moves as it likes, the ball seems to be pulled about. The passenger's equation knows of no such pull, so its forecast, the dashed line, is wrong.",
      key: `${KEY} Solid: the ball. Dashed: where the passenger's equation has it.`,
      figure: [`${places(frame.apart)} m`, "from the ball to where the passenger's equation has it"],
      rows: [["The lift's height", `${signed(frame.lift.h, 2)} m`], ["Its acceleration, which is g", `${signed(frame.lift.a, 2)} m/s²`]],
    }),
    readings: ({ apart, rate, y, lift, seen }) => ({ apart, rate, y, lift: lift.h, kept: Number(seen.kept.is) }),
  },
  local: {
    simulate: (p) => new Phases(p),
    draw: pairs.draw,
    course: pairs.course,
    hand: pairs.hand,
    tell: (frame) => ({
      story: frame.swirl
        ? "This field has a swirl of its own, which no turning of the hands takes away: a real magnetic field. It bends the way of both electrons alike, and the copy still goes along."
        : frame.seen.kept.is
          ? "Let a field A into the equation that goes along with the hands, and the copy goes on alike, however you turn them. A is the electromagnetic field, the one that light is made of: it has to be there so that everybody may set the hands as they like."
          : "At each place the electron has a phase, like the hand of a clock. Turn the hands here and there by different angles. Where they lean, the electron is given another momentum, and the copy goes astray.",
      key: `Colour and hands are the phase of the electron's wave. On the sheet, in the chart and for the arrows of A colours are no phases: ${KEY.replace("Blue", "blue")}`,
      figure: astray(frame),
      rows: [["Amount of electron", frame.number.toFixed(4)], ["Amount of its copy", frame.copy.toFixed(4)]],
    }),
    readings: ({ apart, rate, number, copy, seen }) => ({ apart, rate, number, copy, kept: Number(seen.kept.is) }),
  },
  weak: {
    tell: (frame) => ({
      story: frame.seen.kept.is
        ? frame.seen.masses.is
          ? "With the Higgs field in it, the mass is no longer a number that belongs to the electron. It is how strongly a particle holds on to a field that turns along. So the two may weigh differently and the symmetry is whole."
          : "Three fields make up for it: W⁺ and W⁻, which change one into the other, and a third one, which does not. When a W is given off, an electron becomes a neutrino. That is how the Sun burns."
        : frame.field && frame.seen.masses.is
          ? "The electron weighs more than its neutrino, so one can tell which is which, and the fields alone no longer make up for the turns. For years this seemed to rule the whole idea out."
          : "To the weak force, an electron and its neutrino are two sides of one thing. Turn one partly into the other, here more and there less, and without a field the copy goes astray.",
      key: `Yellow: electron. Purple: neutrino. Double strokes: the fields W, in the colours of what they change into each other. On the sheet ${KEY.replace("Blue", "blue")}`,
      figure: astray(frame), rows: [["Of the copy, electron", frame.theirs[0].toFixed(3)], ["Of the copy, neutrino", frame.theirs[1].toFixed(3)]],
    }),
  },
  colour: {
    tell: (frame) => ({
      story: frame.seen.kept.is
        ? "Eight fields make up for it: the gluons. Each takes one colour away and brings another, so gluons have colour themselves. The ones here are only those that the turns call for: together they push nothing. Real ones ripple and pull on each other, and this step leaves that out."
        : "A quark has a charge of three kinds, called red, green and blue. They have nothing to do with light, but they mix in the same way: all three together are white. Which one is called red is a matter of taste, so turn them at each place as you like. Without a field the copy goes astray.",
      key: `The hues are the quark's colour. Double strokes: gluons, with the colour that goes and the one that comes. On the sheet ${KEY.replace("Blue", "blue")}`,
      figure: astray(frame), rows: turned.NAMES.colour.map((name, i) => [`Of the copy, ${name}`, frame.theirs[i].toFixed(3)]),
    }),
  },
  hidden: {
    simulate: (p, tools) => new hat.Hat(p, tools),
    draw: hat.draw,
    course: hat.course,
    tell: (frame) => ({
      story: frame.tip
        ? "The hat is tipped, so one direction is better than all others, every region picks it, and the field sits a little further out, even in the heat. Now the equation itself has no such symmetry."
        : frame.size < 0.02
          ? "In such heat, as in the first instants of the universe, the field shakes about the middle of its hat and has no direction. Nothing has a mass, and all of them race at the speed of light."
          : "Cooled down, the field has to sit somewhere on the brim. Each region picked a direction by chance, and where they meet stay seams and whirls. The equation is as round as before, but the world is not: W, Z and all matter push against the field and are heavy. Light and gluons do not feel it.",
      key: "In the map the hue is the direction on the hat, as for a phase, and dark is no field. In the race blue is who has no mass. Height on the hat is energy.",
      figure: [`${(246.22 * frame.size).toFixed(0)} GeV`, "is the size of the Higgs field, v"],
      rows: hat.RUNNERS.map(({ name }, k) => [name, frame.masses[k] === 0 ? "no mass" : frame.masses[k] < 0.01 ? `${(1000 * frame.masses[k]).toFixed(3)} MeV` : `${frame.masses[k].toFixed(2)} GeV`]),
    }),
    readings: ({ size, heat, agree, masses }) => ({ size, heat, agree, W: masses[4], Z: masses[5], top: masses[6] }),
  },
  eightfold: {
    simulate: (p) => new eightfold.Family(p),
    draw: eightfold.draw,
    course: eightfold.course,
    hand: eightfold.hand,
    tell: ({ family: which, kinds, year, count, known, found, weight }) => {
      const one = FAMILIES[which].all.filter((it) => found.includes(it.name));
      const omega = which === "ten" && kinds > 2 && year < 1964;
      return {
        story: omega
          ? `It is ${year}, and the tenth place at the bottom is empty. The nine others stand in rows whose weights go up in equal steps, so one can say what has to be there: charge −1, three units of strangeness, and a mass of about ${round(foretold(weight) / 10) * 10} MeV. Gell-Mann said so in 1962. Move the year on.`
          : kinds > 3
            ? "With a fourth quark, charm, each flat pattern becomes the floor of a solid. Every step up swaps one quark for a charm quark, and the top of the ten would be three charm quarks. Nobody has seen that one yet."
            : { eight: "The proton and seven others that weigh about the same stand on a six-cornered pattern, two of them in the middle. That is what a family looks like that can be turned into each other by the group SU(3). Gell-Mann called it the eightfold way in 1961.", ten: "Ten particles in a triangle. The three at its corners, uuu, ddd and sss, look as if they broke the rule that no two alike can be in the same state. That is one way in which people found that quarks have colour.", mesons: "A quark and an antiquark: three times three makes nine. Swap the strange quark for a light one and the weight goes down.", vectors: "The same nine with the spins side by side instead of opposite. They weigh much more, only for that." }[which],
        key: "Each ball stands where its quarks put it: more up quarks to the right, more strange ones further down, more charm ones higher. Hollow: not found yet. The hues of the quarks are no phases, and no colour charges.",
        figure: [`${known} of ${count}`, `found by ${year}`],
        rows: [...one.map((it) => [it.name, `${it.quarks}${it.mass === null ? "" : `, ${it.mass} MeV`}`]), ...(which === "ten" && kinds > 2 ? [["Ω⁻ by equal steps", `${foretold(weight).toFixed(0)} MeV`]] : []), ...(which === "eight" ? [["Half of N and Ξ", `${okubo()[0].toFixed(0)} MeV`], ["Three quarters of Λ, one of Σ", `${okubo()[1].toFixed(0)} MeV`]] : [])],
      };
    },
    readings: ({ count, known, weight, family: which }) => ({ count, known, omega: foretold(weight), kept: Number(!weight), nucleon: Number(which === "eight") }),
  },
  model: {
    simulate: (p) => new everything.World(p),
    draw: everything.draw,
    course: everything.course,
    tell: ({ turned: turn, masses, without, seen, ids }) => ({
      story: without !== "none"
        ? `Without the ${without} the sums on the right do not come out as nought, and the quantum theory contradicts itself. That the two cancel is also why an atom has no charge: the three quarks of a proton carry exactly the opposite of one electron.`
        : !seen.kept.is
          ? "A mass ties the left-handed side of a particle to its right-handed one. But the weak force turns only the left, and the two have different Y. So a mass that is simply written in breaks both symmetries."
          : masses === "higgs"
            ? { colour: "Colour turns the three columns into each other. Neither leptons nor the Higgs take part, so gluons stay without mass.", weak: "The Higgs field turns along with the left-handed ones, so the equation is whole. In the cold it has picked a direction, and W and Z are heavy for it.", phase: "In the cold only one mixture of the weak turns and the phase still shows: the one that turns each at the rate of its electric charge. Its field is the photon." }[turn]
            : { colour: "Three colours, turned into each other: quarks take part, leptons do not. For this there are eight gluons.", weak: "The weak force turns the upper row into the lower, but only on the left. Nature tells left from right. For this there are three fields W.", phase: "The third turn is a phase, but each particle's hand goes at a rate of its own, called Y. For this there is one field B." }[turn],
      key: "Filled hue: colour charge, grey for none. Ring: purple for the upper kind, yellow for the lower. Hand: the phase. The other hues are no phases. What takes no part is faint.",
      rows: ids.map((id) => particle(id)).map((it) => [it.name, `Y ${it.YL < 0 ? "−" : ""}${it.YL % 1 ? "$1/3$" : 1} left, ${it.YR === null ? "none" : `${it.YR < 0 ? "−" : ""}${it.YR % 1 ? `${Math.round(3 * Math.abs(it.YR))}/3` : Math.abs(it.YR)}`} right`]),
    }),
    readings: ({ seen, without }) => {
      const all = everything.sums();
      const both = (k) => (without === "quarks" ? 0 : all.quarks[k]) + (without === "leptons" ? 0 : all.leptons[k]);
      return { weakSum: both(0), cubeSum: both(1), kept: Number(seen.kept.is) };
    },
  },
};
for (const id of ["weak", "colour"]) Object.assign(STEPS[id], {
  simulate: (p) => new turned.Turned(p), draw: turned.draw, course: turned.course, hand: turned.hand,
  readings: ({ apart, number, copy, theirs, seen }) => ({ apart, number, copy, first: theirs[0], second: theirs[1], third: theirs[2] ?? 0, kept: Number(seen.kept.is) }),
});

export default define({
  name: "symmetry",
  title: "Symmetry lab",
  tab: "Symmetry",
  line: "Turn things more here than there, and a force has to appear: light, gluons, gravity.",
  kind: "educational",
  backends: ["js"],
  thumb: { from: 0.5, to: 7, params: { chapter: "colour", carriers: "on" }, width: 620 },
  params: {
    chapter: choice("The step", [["view", "Gravity"], ["local", "Light"], ["weak", "Weak"], ["colour", "Strong"], ["hidden", "Higgs"], ["eightfold", "Eightfold way"], ["model", "Everything"]], "local"),
    moves: choice("The lift", [["shaken", "Shaken"], ["faster", "Faster and faster"], ["hand", "Only by hand"]], "shaken", { when: view }),
    gravity: choice("The field $g$", [["off", "Left out"], ["on", "Let in"]], "off", { when: view }),
    amount: range("How hard", [0.2, 1.2, 0.05], 1, { when: view, off: ({ moves }) => moves === "hand", text: (v) => `${places(v)}×` }),
    photon: choice("The field A", [["off", "Left out"], ["on", "Let in"]], "off", { when: local }),
    swirl: range("A swirl of its own", [-1.4, 1.4, 0.05], 0, { when: local, off: ({ photon }) => photon === "off", text: (v) => signed(v, 2) }),
    carriers: choice("The fields", [["off", "Left out"], ["on", "Let in"]], "off", { when: turning }),
    masses: range("How much heavier the electron is", [0, 1.5, 0.05], 0, { when: weak, text: places }),
    higgs: choice("The Higgs field", [["off", "Left out"], ["on", "Let in"]], "off", { when: weak, off: ({ masses }) => !masses }),
    mix: choice("What is mixed", [["all", "All three"], ["rg", "Red and green"], ["gb", "Green and blue"], ["br", "Blue and red"]], "all", { when: colour }),
    twist: range("How far it is turned", [0, 1.6, 0.05], 1, { when: only("local", "weak", "colour"), text: (v) => `${places(v)}×` }),
    heat: range("How hot the universe is", [0, 240, 5], 230, { when: hidden, text: (v) => `${v} GeV` }),
    energy: range("Energy of each racer", [5, 400, 5], 200, { when: hidden, text: (v) => `${v} GeV` }),
    tip: range("Tip the hat", [0, 1, 0.05], 0, { when: hidden, text: places }),
    family: choice("The family", [["eight", "The eight"], ["ten", "The ten"], ["mesons", "Mesons"], ["vectors", "Mesons that spin"]], "ten", { when: family }),
    kinds: choice("Kinds of quark", [["2", "Up, down"], ["3", "And strange"], ["4", "And charm"]], "4", { when: family }),
    first: choice("A quark", [["u", "Up"], ["d", "Down"], ["s", "Strange"], ["c", "Charm"]], "u", { when: family }),
    second: choice("Another", [["u", "Up"], ["d", "Down"], ["s", "Strange"], ["c", "Charm"]], "u", { when: family }),
    third: choice("And a third", [["u", "Up"], ["d", "Down"], ["s", "Strange"], ["c", "Charm"]], "d", { when: (p) => family(p) && FAMILIES[p.family].of > 2 }),
    weight: range("How much heavier strange is", [0, 1, 0.05], 1, { when: family, text: (v) => `${round(100 * v)}%` }),
    year: range("What was known in", [1932, 2026, 1], 2026, { when: family, text: String }),
    turned: choice("What is turned", [["colour", "Colour"], ["weak", "Weak kinds"], ["phase", "Phase"]], "weak", { when: model }),
    mass: choice("Masses", [["none", "None"], ["hand", "Written in"], ["higgs", "From the Higgs"]], "none", { when: model }),
    without: choice("Leave out", [["none", "Nothing"], ["leptons", "Leptons"], ["quarks", "Quarks"]], "none", { when: model }),
    generation: choice("Generation", [["1", "First"], ["2", "Second"], ["3", "Third"]], "1", { when: model }),
    throw: range("Speed at the start", [0, 1.2, 0.05], 1, { advanced: true, when: local, text: (v) => `${places(v)}×`, note: "It starts anew with this." }),
  },
  modes: "chapter",
  oneRow: true,
  clock: { unit: "s", pace: () => 1.1, step: 0.25 },
  still: 4,
  ...steps(STEPS, {
    label: "At the top a Lagrangian, term by term, with what a symmetry changes in each, and what is left. Below, side by side: a ball seen from outside and from a lift, a particle and a copy of it that somebody has turned, or the Higgs field and its hat.",
    chart: "How far things have come apart over the last seconds, or a race of particles",
  }),
  buttons: [
    { label: "Let gravity in", main: true, play: true, when: (p) => view(p) && p.gravity === "off", set: () => ({ gravity: "on" }) },
    { label: "Take gravity out", main: true, play: true, when: (p) => view(p) && p.gravity === "on", set: () => ({ gravity: "off" }) },
    { label: "Let a field in", main: true, play: true, when: (p) => local(p) && p.photon === "off", set: () => ({ photon: "on" }) },
    { label: "Take the field out", main: true, play: true, when: (p) => local(p) && p.photon === "on", set: () => ({ photon: "off", swirl: 0 }) },
    { label: "Make it a magnet", play: true, when: (p) => local(p) && p.photon === "on" && !p.swirl, set: () => ({ swirl: 1.1 }) },
    { label: "No magnet", play: true, when: (p) => local(p) && p.photon === "on" && Boolean(p.swirl), set: () => ({ swirl: 0 }) },
    { label: "Let gluons in", main: true, play: true, when: (p) => colour(p) && p.carriers === "off", set: () => ({ carriers: "on" }) },
    { label: "Take gluons out", main: true, play: true, when: (p) => colour(p) && p.carriers === "on", set: () => ({ carriers: "off" }) },
    { label: "Let W in", main: true, play: true, when: (p) => weak(p) && p.carriers === "off", set: () => ({ carriers: "on" }) },
    { label: "Make the electron heavier", main: true, play: true, when: (p) => weak(p) && p.carriers === "on" && !p.masses, set: () => ({ masses: 1, higgs: "off" }) },
    { label: "Let the Higgs in", main: true, play: true, when: (p) => weak(p) && p.carriers === "on" && p.masses > 0 && p.higgs === "off", set: () => ({ higgs: "on" }) },
    { label: "From the start", main: true, play: true, when: (p) => weak(p) && p.carriers === "on" && p.masses > 0 && p.higgs === "on", set: () => ({ carriers: "off", masses: 0, higgs: "off" }) },
    { label: "Cool it down", main: true, play: true, when: (p) => hidden(p) && p.heat > hat.HOT, set: () => ({ heat: 0 }) },
    { label: "Heat it up", main: true, play: true, when: (p) => hidden(p) && p.heat <= hat.HOT, set: () => ({ heat: 230 }) },
    { label: "Race again", act: "race", play: true, when: hidden },
    { label: "Back to 1963", main: true, play: true, when: (p) => family(p) && p.year > 1963, set: () => ({ year: 1963, family: "ten", kinds: "3", first: "s", second: "s", third: "s", weight: 1 }) },
    { label: "Find it", main: true, play: true, when: (p) => family(p) && p.year <= 1963, set: () => ({ year: 1964 }) },
    { label: "Let charm in", play: true, when: (p) => family(p) && p.kinds !== "4", set: () => ({ kinds: "4", year: 2026 }) },
    { label: "Write masses in", main: true, play: true, when: (p) => model(p) && p.mass === "none", set: () => ({ mass: "hand" }) },
    { label: "Use the Higgs", main: true, play: true, when: (p) => model(p) && p.mass === "hand", set: () => ({ mass: "higgs" }) },
    { label: "Take masses out", main: true, play: true, when: (p) => model(p) && p.mass === "higgs", set: () => ({ mass: "none" }) },
    { label: "New copy", act: "again", play: true, when: only("local", "weak", "colour", "view") },
  ],
  words: [STORY, "If a symmetry is to hold at each place by itself, and not only for everything at once, there has to be something between the places that keeps track. That something is a force."],
  leavesOut: "What the fields do by themselves: here they are given by how the copy is turned, and have no motion of their own. Where there is a wave, it is slow, has no spin and lives in two dimensions.",
  notes: [
    ["Global and local", "Turning everything alike keeps something: that is Noether's theorem, and the Noether lab is about it. Turning each place by itself is a much stronger demand. The derivative in the equation compares neighbours, so it notices, and only a field that keeps track of the turns can make up for it. H. Weyl found this for the phase in 1929, C. N. Yang and R. Mills for turns that mix things in 1954."],
    ["What pops out is the field, not the particle", "The electron and the quark are there from the start. What has to be added is what goes between: A, whose ripples are photons, three fields W, eight fields G. Here the fields are given by how the copy is turned. Such a field can be turned away again, and its strength $F$ is nought everywhere: it shows that the bookkeeping works, and pushes nothing. Only the magnet in the step of light has a strength. For fields that ripple, and for W and gluons that pull on each other, the equation needs a term of its own, $-\\tfrac14F^2$, which the first steps leave out."],
    ["Gravity from a lift", "A shift by $h(t)$ is the same everywhere in the lift but another at each moment. The field $g = \\ddot h$ makes up for it, apart from a total time derivative, which changes no motion. Letting the shift differ from place to place as well leads to general relativity. A field that a lift can take away is no gravity of a planet: that one differs from place to place, as a magnet's swirl does in the next step."],
    ["The weak force, simplified", "The wave here is slow and has no spin. In nature only left-handed particles take part in the weak turns, and the last step shows that. The masses are a stand-in too: here Φ is a matrix that turns along, while the real Higgs field is a pair of numbers that ties the left-handed electron to the right-handed one. What the step shows holds for both: a fixed difference spoils the symmetry, a field in its place does not."],
    ["Colour charge", "Red, green and blue are names for three states of a quark. Turns of three things into each other, leaving out a common phase, are SU(3) and have eight directions, so there are eight gluons. Each double stroke is the field on the links at a place, and shows the two colours that it exchanges most. That gluons pull on each other and that no quark gets out alone comes from the field's own term, and this picture shows neither."],
    ["A symmetry that hides", "The map shows one complex number at each place, with neighbours that pull on each other, some shaking by the heat, and friction. The real Higgs field is two complex numbers. Because its symmetry is local, the direction in the hat is no observable there, and the whirls could be combed away; what remains are the masses. In the simplest estimate the field appears below about 160 GeV. In the Standard Model the change is smooth, at about that temperature. A tipped hat stands for a term that breaks the symmetry openly. The Standard Model has none."],
    ["What a race shows", "A particle with mass $m$ and energy $E$ runs at $\\sqrt{1 - m^2/E^2}$ of the speed of light. All masses here go as the size of the Higgs field at the lowest point of its hat, which holds for W, Z, the quarks and the charged leptons. In a real hot gas particles also get heavier by what they keep bumping into, and the race leaves that out. Most of a proton's mass is something else: the energy of its gluons and quarks."],
    ["The eightfold way", "Up, down and strange can be turned into each other only everywhere alike, and only nearly, because strange is heavier. So this symmetry makes no force, but it makes families: M. Gell-Mann and Y. Ne'eman, 1961. It is a different SU(3) from that of colour, which is exact and local. In 1964 Gell-Mann and G. Zweig explained the families by quarks, and the $\\Omega^-$ was found at Brookhaven. Charm is so much heavier that the solids show how to count, and hardly a symmetry of the masses."],
    ["Where the masses are from", "Masses are rounded values of the Particle Data Group, for the doubly charmed ones of LHCb: $\\Xi_{cc}^{++}$ in 2017, $\\Xi_{cc}^+$ and $\\Omega_{cc}^+$ in 2026. A year is that of the first convincing report, and for a few that is a matter of taste. $\\pi^0$, $\\eta$ and $\\eta'$ are mixtures of uū, $d\\bar d$ and $s\\bar s$, and so are $\\rho^0$ and ω, so the quarks shown for them are only places in the pattern. The slider for the strange quark's weight draws a straight line between the real masses and those of the family without strangeness."],
    ["All on one map", "Matter comes three times over with the same numbers, so one generation is enough. $Q = T_3 + Y/2$ gives the electric charge. Whether a term minds a turn is worked out from these numbers. No right-handed neutrino is on the map because none has been seen. That neutrinos do weigh a little shows that the map is not complete. The Standard Model lab draws what all of this does, as Feynman diagrams, and in Build your own universe you can change it."],
    ["How exact it is", "Electron, quark and their copies live on 60 by 60 or 40 by 40 points with the fields on the links between them, as K. Wilson put gauge theory on a lattice in 1974, with $\\hbar = m = q = 1$. With its field a copy stays the same as the turned particle to about one part in $10^{12}$, for turns of any size. Particle and copy are worked out apart from each other."],
  ],
});
