// The levels of the Feynman diagram lab: a particle to make, a choice of what to collide, some vertices, and a range of energies. The better the rate, the more stars.
// The rate is that of the whole reaction, with all diagrams that have the same lines outside, because that is the one that means something. Nothing here draws.

import { FERMIONS, PARTICLES, anti, kindOf, reaction as written, vertexOf } from "./standard-model.js";
import { CUT, crossSection, endless, fitting, peaked, reactionOf, threshold, total, width } from "./feynman.js";
import { running } from "./rates.js";
import { boardFor, join, loose, reachOut, read, solve } from "./feynman-sandbox.js";

/**
 * `make` is the particle that has to come out, itself or its antiparticle, once or `twice`, and `show` the one of the two that the board names if it can only be that. `from` lists what may go in, `parts` the vertices on the tray, all if there are
 * none. `span` is the range of energies in GeV and `start` where the slider stands at first. `best` is the best there is, as [what goes in, what comes out, energy, rate in
 * pb or, for a decay, in GeV], which the tests find again by trying everything.
 */
export const LEVELS = Object.freeze([
  {
    id: "peak", name: "Two muons", make: "m", from: [["e", "e~"]], parts: ["ffA", "ffZ", "ffH"], span: [20, 300], start: 40, best: [["e", "e~"], ["m", "m~"], 91.21, 1983.6],
    ask: "Make muons out of an electron and a positron. Draw a way for it to happen, then move the energy to where it happens most.",
    won: "At 91.2 GeV the two together weigh as much as a Z, and it is made for real. LEP at CERN ran at this energy for six years and saw 17 million of them.",
  },
  {
    id: "quick", name: "The quickest electron", make: "e", from: [["m"], ["l"], ["H"], ["Z"], ["W-"]], parts: ["ffA", "ffZ", "ffW", "ffH"], span: null, best: [["W-"], ["e", "ve~"], null, 0.22708],
    ask: "Something falls apart, and an electron comes out. Which of these does it soonest?",
    won: "A W is gone within 3 × 10⁻²⁵ s, one time in nine as an electron and its antineutrino. A muon has to go by way of a W that is far too heavy for it, and so it lives long enough to go through your hand.",
  },
  {
    id: "only", name: "Only a W", make: "m", from: [["u", "d~"], ["e", "ve~"]], parts: ["ffW"], span: [20, 300], start: 150, best: [["e", "ve~"], ["m", "vm~"], 80.38, 53933],
    ask: "Make a muon with nothing but the vertex of the W.",
    won: "This is Glashow's resonance of 1960. In 2016 an antineutrino from far outside our galaxy hit an electron in the ice of the South Pole with just the energy for it, and the IceCube detector saw what came of it.",
  },
  {
    id: "strange", name: "Turning strange", make: "s", show: "s~", from: [["c", "d~"], ["u", "d~"]], parts: ["ffW"], span: [20, 300], start: 40, best: [["u", "d~"], ["c", "s~"], 80.38, 24252],
    ask: "Nothing on the left is strange. Make a strange antiquark, again with only the W. What comes out beside it matters: press the end of a line to make it another particle.",
    won: "A strange antiquark goes best with a charm quark. With an up it happens 19 times less often, because a W crosses from one generation to another only now and then.",
  },
  {
    id: "matter", name: "Matter from light", make: "e", from: [["A", "A"]], parts: ["ffA"], span: [0.00105, 0.05], start: 0.02, best: [["A", "A"], ["e", "e~"], 0.0014337, 1.7006e11],
    ask: "Two flashes of light, and nothing else. Make an electron.",
    won: "Breit and Wheeler worked this out in 1934. The best energy is not much above what the pair weighs, 1.02 MeV, and there the two flashes seem to each other a quarter as large as an electron does to soft light.",
  },
  {
    id: "heavy", name: "The heaviest", make: "t", from: [["e", "e~"], ["A", "A"], ["g", "g"], ["u", "u~"]], parts: null, span: [250, 3000], start: 300, best: [["u", "u~"], ["t", "t~"], 403, 15.079],
    ask: "Make top quarks. One weighs almost as much as an atom of tungsten, so bring enough energy.",
    won: "The strong force does it best. In 1995 the top was found at the Tevatron, which collided quarks with antiquarks. At the LHC it is mostly gluons, only because protons at that energy have so many of them.",
  },
  {
    id: "higgs", name: "A Higgs", make: "H", from: [["u", "u~"], ["u", "d~"], ["e", "e~"]], parts: null, span: [130, 3000], start: 1000, best: [["e", "e~"], ["Z", "H"], 244.7, 0.24085],
    ask: "Make a Higgs. It meets things the more, the heavier they are, and nothing on the left is heavy.",
    won: "The way there is by a heavy boson that sheds a Higgs. The machines that are planned as Higgs factories, FCC-ee and CEPC, are to run at 240 GeV for this reason.",
  },
  {
    id: "flash", name: "W from a flash", make: "W", from: [["u", "u~"], ["e", "e~"], ["e", "A"], ["A", "A"]], parts: null, span: [85, 3000], start: 120, best: [["A", "A"], ["W+", "W-"], 3000, 86.827],
    ask: "Make W bosons. Most ways get worse as the energy grows. One does not.",
    won: "Two photons make pairs of W at a rate that climbs and then stays, because the W that passes between them goes nearly straight ahead. ATLAS saw it happen at the LHC in 2020.",
  },
  {
    id: "two", name: "Two at once", make: "H", twice: true, from: [["e", "e~"], ["W+", "W-"], ["Z", "Z"]], parts: null, span: [260, 3000], start: 400, best: [["Z", "Z"], ["H", "H"], 3000, 7.7026],
    ask: "Make two Higgs bosons in one go.",
    won: "One of these diagrams has a Higgs that meets two of its own kind. It works against the others, and from how much one could read off the shape of the field that gives everything its mass. At the LHC they are still looking for the first sure sign of such pairs.",
  },
  {
    id: "needle", name: "The needle", make: "l", from: [["e", "e~"], ["m", "m~"]], parts: ["ffH"], span: [124.8, 125.4], start: 124.85, best: [["m", "m~"], ["l", "l~"], 125.13, 14.332],
    ask: "Make taus by way of a Higgs, and hit the energy where it shows. The photon and the Z make them too, so there is always something.",
    won: "The Higgs is only 4 MeV wide, one part in 30,000 of its mass. A muon collider that could hold its energy that well would make them one by one like this. Electrons would do 40,000 times worse, being so light.",
  },
].map(Object.freeze));
/**
 * Levels out of the textbooks: a reaction of the sandbox, called by its name there, whose diagrams are all to be found. Half of them earn two stars, all of them three, and one that
 * the lab has shown does not count.
 */
export const CLASSICS = Object.freeze([
  {
    id: "muon", name: "Muon decay",
    ask: "A muon falls apart into an electron and two neutrinos. Four lines of matter meet, but no vertex takes four. What stands between them?",
    won: "Fermi described decays like this in 1933 with all four at one point. At 0.1 GeV nobody can tell the difference, because the W in between is 760 times heavier than the muon.",
  },
  {
    id: "compton", name: "Compton scattering",
    ask: "Light bounces off an electron. It is taken in and sent out again, and not always in that order.",
    won: "Compton saw in 1923 that the light comes back redder, as a ball would that has hit another. Klein and Nishina added up these two in 1929, one of the first sums of its kind.",
  },
  {
    id: "photons", name: "Pair annihilation",
    ask: "An electron and a positron end as two flashes of light. Photons do not meet each other, so an electron has to stand between them.",
    won: "Dirac worked out this rate in 1930, before anyone had seen a positron. A PET scanner in a hospital looks for these two flashes.",
  },
  {
    id: "creation", name: "Pair creation",
    ask: "The same the other way round: light in, matter out.",
    won: "Turn annihilation round in time, and its two diagrams become these. Breit and Wheeler proposed it in 1934.",
  },
  {
    id: "neutrino", name: "Neutrino on electron",
    ask: "A neutrino has no charge, so light is of no use here. Two other carriers are.",
    won: "'t Hooft worked this out in 1971. When the one with the Z was seen at CERN in 1973, with a muon's neutrino that has no other way, it was the first sign that there is a Z.",
  },
  {
    id: "emu", name: "Electron on muon",
    ask: "Two particles with charge that are not alike pass each other. What can they hand across?",
    won: "The photon's diagram is Rutherford's scattering with spin and recoil in it. Those of the Z and the Higgs are there too, and at this energy they hardly count: look at their numbers.",
  },
  {
    id: "muons", name: "Muon pairs",
    ask: "The first reaction in most courses: an electron and a positron become a muon and its antiparticle.",
    won: "Well below the Z the photon does it all, and the rate is 4πα²/3s. Counting hadrons against these muons showed that quarks have three colours.",
  },
  {
    id: "drellyan", name: "Drell and Yan's muons",
    ask: "Now it is a quark and its antiquark that become two muons.",
    won: "Drell and Yan described it in 1970 for protons that collide. The J/ψ, the Υ and the Z were first seen as peaks in pairs of leptons like this one.",
  },
  {
    id: "moller", name: "Møller scattering",
    ask: "Two electrons, alike in every way. So nobody can say which of them went where.",
    won: "Each carrier comes twice, with the electrons swapped, and with a minus sign between the two. Møller had the photon's pair of them in 1932.",
  },
  {
    id: "bhabha", name: "Bhabha scattering",
    ask: "An electron and a positron, before and after. They can pass each other by, or vanish and come back.",
    won: "Bhabha added up the two with a photon in 1936. Colliders count such events at small angles to know how much they have collided.",
  },
].map((l) => Object.freeze({ ...l, goal: l.id, from: [[]], parts: null, span: null })));
export const ALL = Object.freeze([...LEVELS, ...CLASSICS]);
export const levelOf = (id) => ALL.find((l) => l.id === id) ?? LEVELS[0];

/** What share of the best rate earns the second star and the third. The first is for making it at all. */
export const STARS = [0.3, 0.9];
const HALVES = [0.5, 1]; // the same of the diagrams of a level out of the textbooks
const earned = (share, steps) => (share > 0 ? 1 + steps.filter((s) => share >= s).length : 0);
export const starsFor = (share) => earned(share, STARS);
/** The stars of a level by its name, for the share of it that somebody has. */
export const starsIn = (id, share) => earned(share, levelOf(id).goal ? HALVES : STARS);

const known = new Map();
/** The rate of a reaction with all its diagrams: in pb at an energy, over the angles where it has a bound, or in GeV for a decay. */
export function rateOf(ins, outs, E = null) {
  const name = `${ins} ${outs} ${E}`;
  if (!known.has(name)) {
    const it = reactionOf(ins, outs);
    let v = 0;
    if (it.diagrams.length) {
      if (ins.length === 1) v = total(width(it, fitting(it, kindOf(ins[0]).mass, running)));
      else if (E > threshold(it)) v = total(crossSection(it, E, fitting(it, E, running), { cut: peaked(it, E) ? CUT : 1 }));
    }
    if (known.size > 20000) known.clear();
    known.set(name, max0(v));
  }
  return known.get(name);
}
const max0 = (v) => (v > 0 ? v : 0);
export const shareOf = (level, rate) => rate / level.best[3];

const isIt = (level, code) => kindOf(code).id === level.make;
export const hits = (level, outs) => outs.filter((c) => isIt(level, c)).length >= (level.twice ? 2 : 1);

/** The board that a level starts with: only what goes in. */
export const startOf = (level, beam) => boardFor({ ins: level.from[beam], outs: [] });
/** Lets a loose line be the particle that is asked for, if one can be. What a hand has settled stays. */
export function aim(board, level) {
  const got = solve(board);
  if (!got || !FERMIONS.includes(level.make)) return board;
  const open = loose(board).filter(([id]) => id in got);
  if (open.some(([id, i]) => isIt(level, got[id][i]))) return board;
  for (const [id, i] of open) {
    const now = got[id][i];
    if (kindOf(now).spin !== 1 / 2 || board.pins[`${id}:${i}`]) continue;
    const next = { ...board, pins: { ...board.pins, [`${id}:${i}`]: now.endsWith("~") ? anti(level.make) : level.make } };
    if (solve(next)) return next;
  }
  return board;
}
/** What a new vertex takes hold of in a level: whatever is near, as in the sandbox, unless a single other line would make what is asked for. */
export function dock(board, id, size, level) {
  const near = reachOut(board, id, size);
  const best = { ...near, board: aim(near.board, level) };
  if (standing(best.board, level).state === "made") return best;
  const legs = vertexOf(board.vertices.find((v) => v.id === id).kind).legs;
  for (const end of loose(board)) {
    if (end[0] === id) continue;
    for (let i = 0; i < legs.length; i++) {
      const out = join(board, end, [id, i]).board;
      const next = out && aim(out, level);
      if (next && standing(next, level).state === "made") return { board: next, joined: 1, why: null };
    }
  }
  return best;
}
const order = (code) => PARTICLES.indexOf(kindOf(code)) + (code.endsWith("~") || code === "W+" ? 100 : 0); // matter first
/**
 * How a board stands in a level: { state, ins, outs, reaction, name }. `state` is "empty", "open" while something on the left has nowhere to go, "pieces", "loop", "one" for
 * two that only become one, "many", "other" if what is asked for is not there, or "made". Every loose line goes out.
 */
export function standing(board, level) {
  if (!board.vertices.length) return { state: "empty" };
  const is = read(board);
  if (is.why === "pieces") return { state: "pieces" };
  if (!is.complete) return { state: "open" };
  if (is.why === "loop") return { state: "loop" };
  const { ins, outs } = is;
  const it = { ins, outs, name: written(ins, [...outs].sort((a, b) => order(a) - order(b))) };
  if (outs.length === 1) return { ...it, state: "one" };
  if (outs.length > (ins.length === 1 ? 3 : 2)) return { ...it, state: "many" };
  if (endless(it)) return { ...it, state: "soft" };
  return { ...it, state: hits(level, outs) ? "made" : "other", index: is.index, reaction: is.reaction };
}
/** The board with its loose lines drawn out to the right side, in the order of `heights`: { "v1:2": y }. The lines that this adds come after the board's own. */
export function drawnOut(board, heights = {}) {
  const got = solve(board);
  const open = loose(board).sort((a, b) => (heights[a.join(":")] ?? 0) - (heights[b.join(":")] ?? 0));
  return {
    ...board, ports: [...board.ports, ...open.map(([id, i], n) => ({ id: `q${n}`, code: anti(got[id][i]), out: true }))],
    joins: [...board.joins, ...open.map((end, n) => [end, [`q${n}`, 0]])],
  };
}
