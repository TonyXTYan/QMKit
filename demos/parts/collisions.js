// What the Standard Model lab shows of a few reactions: their diagrams as boards, the rate against energy for any choice of diagrams, the arrows that the diagrams add, and
// what was measured. The amplitudes come from feynman.js and the loops from rates.js.

import { MW, MZ, kindOf, particle, reaction as written } from "./standard-model.js";
import { CUT, angular, arrows, collide, crossSection, fitting, momentum, peaked, reactionOf } from "./feynman.js";
import { DECAYS, LOOPS, MEASURED, MOMENT, RUNNERS, alphaAt, decays, hadrons, lightLoops, moment, pairs, running, shifts, toPhotons } from "./rates.js";
import { EMPTY, laidOut } from "./feynman-sandbox.js";

const { PI, acos, cos, max, min, sqrt } = Math;
const ME = particle("e").mass;

/** W pairs from e⁻e⁺ as OPAL measured them, √s in GeV, σ and its error in pb (Eur. Phys. J. C 52, 767, 2007, table 9). */
export const OPAL = [[161.3, 3.56, 0.89], [172.11, 12.14, 1.36], [182.68, 15.38, 0.62], [188.63, 16.22, 0.37], [191.61, 15.87, 0.87], [195.54, 18.21, 0.58], [199.54, 16.23, 0.55], [201.65, 17.94, 0.82], [204.88, 15.99, 0.53], [206.56, 17.58, 0.44]];
/** Shares of the Higgs' decays as measured at the LHC (Particle Data Group, 2026), in the order of DECAYS, with their errors. */
export const SHARES = [[0.53, 0.08], [0.257, 0.025], null, [0.06, 0.008], null, [0.028, 0.003], [0.0025, 0.0002]];

/**
 * The reactions. `span` is the range of the energy, `least` where the curve starts, `spins` the helicities whose arrows are shown, twice the spin for a fermion, and `only` those
 * that the rate counts, if not all.
 */
export const REACTIONS = Object.freeze({
  muons: { ins: ["e", "e~"], outs: ["m", "m~"], span: [12, 400], spins: [-1, 1, -1, 1], points: 3, told: "a left-handed electron and a right-handed positron, going out the same way round" },
  bhabha: { ins: ["e", "e~"], outs: ["e", "e~"], span: [12, 400], spins: [-1, 1, -1, 1], points: 14, told: "a left-handed electron and a right-handed positron, going out the same way round" },
  compton: { ins: ["e", "A"], outs: ["e", "A"], span: [0.001, 100], spins: [-1, -1, -1, -1], points: 12, told: "a left-handed electron and left-handed light, going out the same way round" },
  pairs: { ins: ["e", "e~"], outs: ["W-", "W+"], span: [161, 3000], spins: [-1, 1, 0, 0], points: 20, told: "W bosons that swing along their flight, from a left-handed electron" },
  bosons: { ins: ["W+", "W-"], outs: ["Z", "Z"], span: [183, 5000], spins: [0, 0, 0, 0], only: [[0], [0], [0], [0]], points: 16, told: "bosons that all swing along their flight" },
});
/** The energy about the middle for light of k MeV on an electron at rest. */
export const middle = (k) => sqrt(ME * ME + 2 * ME * k * 1e-3);
const energyOf = (id, x) => (id === "compton" ? middle(x) : x);
const cutOf = (id, E) => (id !== "compton" && peaked(reactionOf(REACTIONS[id].ins, REACTIONS[id].outs), E) ? CUT : 1);

function table(id, x) {
  const { ins, outs, points, only = null } = REACTIONS[id];
  const r = reactionOf(ins, outs);
  const E = energyOf(id, x);
  const k = fitting(r, E, running);
  if (id !== "pairs") return crossSection(r, E, k, { cut: cutOf(id, E), points, only });
  // For electrons this fast only opposite hands count: the other two ways are smaller by (m/E)².
  const [a, b] = [[-1, 1], [1, -1]].map(([p, q]) => crossSection(r, E, k, { points, only: [[p], [q]] }));
  return a.map((v, i) => (v + b[i]) / 4);
}
const steps = (a, b, n, extra = []) => [...Array.from({ length: n + 1 }, (_, i) => a * (b / a) ** (i / n)), ...extra.filter((v) => v > a && v < b)].sort((p, q) => p - q);
const POLE = [-26, -17, -12, -8, -6, -4.5, -3.5, -2.6, -2, -1.5, -1.1, -0.8, -0.5, -0.25, 0, 0.25, 0.5, 0.8, 1.1, 1.5, 2, 2.6, 3.5, 4.5, 6, 8, 12, 17, 26].map((v) => MZ + v);
const GRIDS = {
  muons: () => steps(12, 400, 36, POLE), bhabha: () => steps(12, 400, 30, POLE), compton: () => steps(0.001, 100, 40),
  pairs: () => steps(161, 3000, 34, [162, 163, 165, 168, 172, 180]), bosons: () => steps(183, 5000, 36, [184, 186, 190]),
};
const kept = new Map();
const once = (name, make) => {
  if (!kept.has(name)) kept.set(name, make());
  return kept.get(name);
};
/** The rate against energy as [x, table] for each point, worked out once. */
const grid = (id) => once(id, () => GRIDS[id]().map((x) => [x, table(id, x)]));
const some = (t, on) => {
  const n = on.length;
  let sum = 0;
  for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) if (on[i] && on[j]) sum += t[i * n + j];
  return max(sum, 0);
};
const all = (n) => Array.from({ length: n }, () => true);

/** Boards for what has loops, in the same way as a tree. `quiet` ones have too many lines inside to name them. Outer lines are ports, and `bends` says of a join, by its number, how far it bulges. */
const board = (ports, vertices, joins) => ({ ...EMPTY, ports: ports.map(([code, out], i) => ({ id: `p${i}`, code, out: Boolean(out) })), vertices: vertices.map(([kind, x, y], i) => ({ id: `v${i + 1}`, kind, x, y })), joins: joins.map(([a, b]) => [a, b]),
  bends: Object.fromEntries(joins.flatMap(([, , bend], n) => (bend === undefined ? [] : [[n, bend]]))),
});
const bubble = (f) => ({ ...board([["A"], ["A", 1]], [["ffA", 0.32, 0.5], ["ffA", 0.68, 0.5]], [[["p0", 0], ["v1", 2]], [["v2", 2], ["p1", 0]], [["v1", 1], ["v2", 0], 0.42], [["v2", 1], ["v1", 0], 0.42]]), pins: { "v1:0": f } });
const triangle = (id) => (id === "W"
  ? { quiet: true, ...board([["H"], ["A", 1], ["A", 1]], [["WWH", 0.34, 0.5], ["WWA", 0.68, 0.2], ["WWA", 0.68, 0.8]], [[["p0", 0], ["v1", 2]], [["v1", 0], ["v2", 1]], [["v2", 0], ["v3", 1]], [["v3", 0], ["v1", 1]], [["v2", 2], ["p1", 0]], [["v3", 2], ["p2", 0]]]) }
  : { ...board([["H"], ["A", 1], ["A", 1]], [["ffH", 0.34, 0.5], ["ffA", 0.68, 0.2], ["ffA", 0.68, 0.8]], [[["p0", 0], ["v1", 2]], [["v1", 1], ["v2", 0]], [["v2", 1], ["v3", 0]], [["v3", 1], ["v1", 0]], [["v2", 2], ["p1", 0]], [["v3", 2], ["p2", 0]]]), pins: { "v1:0": id }, quiet: true });
/** An electron that meets a photon with `n` more photons round the place. */
const nested = (n) => {
  const xs = Array.from({ length: 2 * n + 1 }, (_, i) => 0.5 + (0.36 * (i - n)) / n);
  const line = xs.map((x) => ["ffA", x, 0.66]);
  const joins = [[["p0", 0], ["v1", 0]], ...xs.slice(1).map((_, i) => [[`v${i + 1}`, 1], [`v${i + 2}`, 0]]), [[`v${2 * n + 1}`, 1], ["p1", 0]], [["p2", 0], [`v${n + 1}`, 2]]];
  for (let i = 0; i < n; i++) joins.push([[`v${i + 1}`, 2], [`v${2 * n + 1 - i}`, 2], 0.3 + 0.03 * i]);
  return { ...board([["e"], ["e", 1], ["A"]], line, joins), places: { p0: [0, 0.66], p1: [1, 0.66], p2: [0.5, 0.94] }, quiet: true };
};
const tree = (ins, outs) => laidOut(reactionOf(ins, outs), 0);

/** The processes, each as `what(settings)` that returns cards, curves and arrows ready to draw. */
export const PROCESSES = Object.freeze([
  ["muons", "Muons from e⁻e⁺"], ["hadrons", "Hadrons from e⁻e⁺"], ["bhabha", "e⁻e⁺ to e⁻e⁺"], ["compton", "Light on an electron"], ["pairs", "W pairs from e⁻e⁺"],
  ["bosons", "W bosons into Z"], ["charge", "The charge that runs"], ["moment", "The electron as a magnet"], ["photons", "Higgs into light"], ["decays", "What a Higgs becomes"],
]);
const CARDS = {
  hadrons: () => ["u"].flatMap((q) => laidAll(["e", "e~"], [q, `${q}~`]).slice(0, 2)),
  charge: () => RUNNERS.map(([id]) => bubble(id === "quarks" ? "u" : id)),
  moment: () => [1, 2, 3, 4, 5].map(nested),
  photons: () => LOOPS.map(([id]) => triangle(id)),
  decays: () => [["b", "b~"], ["W+", "W-"], ["g", "g"], ["l", "l~"], ["c", "c~"], ["Z", "Z"], ["A", "A"]].map((outs) => (outs[0] === "g" || outs[0] === "A" ? glued(outs[0]) : tree(["H"], outs))),
};
/** Into gluons and light by way of a top. */
const glued = (code) => {
  const it = triangle("t");
  return { ...it, ports: it.ports.map((p) => (p.code === "A" ? { ...p, code } : p)), vertices: it.vertices.map((v) => (v.kind === "ffA" && code === "g" ? { ...v, kind: "ffg" } : v)) };
};
function laidAll(ins, outs) {
  const r = reactionOf(ins, outs);
  return r.diagrams.map((_, i) => laidOut(r, i));
}
export const cardsOf = (id) => once(`cards ${id}`, () => (CARDS[id] ? CARDS[id]() : laidAll(REACTIONS[id].ins, REACTIONS[id].outs)));
/** What each card is called in a sentence and in a legend. */
export function namesOf(id) {
  if (id === "charge") return RUNNERS.map(([, name]) => name);
  if (id === "moment") return MOMENT.map((_, i) => `${i + 1} ${i ? "loops" : "loop"}`);
  if (id === "photons") return LOOPS.map(([, name]) => name);
  if (id === "decays") return DECAYS.map(([, name]) => name);
  if (id === "hadrons") return ["γ", "Z"];
  const { ins, outs } = REACTIONS[id];
  return id === "compton" ? ["absorbed first", "sent out first"] : namesIn(reactionOf(ins, outs), id !== "pairs");
}
/** The arrows of a goal of the sandbox, at 60° and for the spins and colours that bring most of its diagrams to bear. */
export const goalArrows = (goal) => once(`arrows ${goal.id}`, () => {
  const r = reactionOf(goal.ins, goal.outs);
  return goal.E ? arrows(r, collide(r, goal.E, PI / 3), fitting(r, goal.E, running)) : [[1, 0]];
});
/** What tells the diagrams of a reaction apart: the line inside, and with `more` also the way it goes where there are several. */
export function namesIn({ diagrams }, more = true) {
  const several = new Set(diagrams.map((d) => d.channel)).size > 1;
  const name = (d) => (d.channel === "contact" ? "contact" : !d.carrier ? "the only one" : `${kindOf(d.carrier).name}${several && ["t", "u"].includes(d.channel) && more ? ` (${d.channel})` : ""}`);
  return diagrams.map(name);
}
export const titleOf = (id) => (REACTIONS[id] ? written(REACTIONS[id].ins, REACTIONS[id].outs) : { hadrons: "e⁻ e⁺ → hadrons", charge: "1/α", moment: "a = (g − 2)/2", photons: "H → γ γ", decays: "H → …" }[id]);

/** The rate at one setting, with the diagrams that are `on`. */
export function rate(id, x, on) {
  const t = once(`${id} at ${x}`, () => table(id, x));
  if (kept.size > 400) for (const k of kept.keys()) if (k.includes(" at ")) kept.delete(k); // a slider leaves many behind
  return { value: some(t, on), whole: some(t, all(on.length)), alone: on.map((_, i) => t[i * on.length + i]), cut: cutOf(id, energyOf(id, x)) };
}
/** Curves of the rate: with the diagrams that are on, with all, and each alone. */
export const curves = (id, on) => ({
  now: grid(id).map(([x, t]) => [x, some(t, on)]), whole: grid(id).map(([x, t]) => [x, some(t, all(on.length))]),
  alone: on.map((_, i) => grid(id).map(([x, t]) => [x, t[i * on.length + i]])),
});
/** For an angle in the rest frame of the electron, as Compton's is told, that about the common middle. */
export function toMiddle(k, theta) {
  const [w, after] = [k * 1e-3, (k * 1e-3) / (1 + ((k * 1e-3) / ME) * (1 - cos(theta)))];
  const p = momentum(middle(k), ME, 0);
  return acos(max(-1, min(1, 1 - (2 * w * after * (1 - cos(theta))) / (2 * p * p))));
}
/** The amplitudes of a reaction's diagrams for the helicities that it shows, turned so that the first is real: [re, im] each. */
export function arrowsOf(id, x, theta) {
  const { ins, outs, spins } = REACTIONS[id];
  const r = reactionOf(ins, outs);
  const E = energyOf(id, x);
  const angle = id === "compton" ? toMiddle(x, theta) : theta;
  return arrows(r, collide(r, E, angle), fitting(r, E, running), spins);
}
/** dσ/dΩ against the angle in degrees, with the diagrams that are on and with all. For Compton in the electron's rest frame. */
export function byAngle(id, x, on, n = 60) {
  const { ins, outs, only = null } = REACTIONS[id];
  const r = reactionOf(ins, outs);
  const E = energyOf(id, x);
  const k = fitting(r, E, running);
  const edge = id === "compton" || !peaked(r, E) ? 0.5 : 10;
  const out = { now: [], whole: [] };
  for (let i = 0; i <= n; i++) {
    const deg = edge + ((180 - 2 * edge) * i) / n;
    const th = (deg * PI) / 180;
    let by = 1;
    let angle = th;
    if (id === "compton") { // dΩ about the middle for dΩ at rest: (k′/p)²
      angle = toMiddle(x, th);
      by = ((x * 1e-3) / (1 + ((x * 1e-3) / ME) * (1 - cos(th))) / momentum(E, ME, 0)) ** 2;
    }
    const t = angular(r, E, angle, k, { only });
    out.now.push([deg, by * some(t, on)]);
    out.whole.push([deg, by * some(t, all(on.length))]);
  }
  return out;
}

// --- what has loops or hadrons --------------------------------------------------------------------------------------------------
const both = (on) => ({ photon: on[0], Z: on[1] });
export const ratio = (E, on) => {
  const it = hadrons(E, both(on));
  return { ...it, total: it.R == null ? 0 : it.R * it.muons };
};
export const ratioCurves = () => once("ratio", () => {
  const xs = steps(2, 400, 90, [...POLE, 3.729, 3.731, 10.559, 10.561, 345.1, 345.3]);
  return [[true, true], [true, false], [false, true]].map((on) => xs.map((E) => [E, hadrons(E, both(on)).R]));
});
export const chargeCurve = (on) => steps(0.0005, 1000, 90).map((Q) => [Q, 1 / alphaAt(Q, on)]);
export const momentGaps = () => MOMENT.map((_, i) => [i + 1, Math.abs(moment(i + 1) - MEASURED[0])]);
export const lightCurve = (on) => steps(60, 600, 110, [2 * MW - 0.5, 2 * MW, 2 * MW + 0.5, 345, 345.2, 345.4]).map((M) => [M, toPhotons(M, on)]);
export const lightArrows = (M) => lightLoops(M).map(([re, im]) => [-re, -im]);
export const shareCurves = () => once("shares", () => {
  const list = Array.from({ length: 61 }, (_, i) => 100 + 1.7 * i).map((M) => [M, decays(M)]);
  return DECAYS.map((_, i) => list.map(([M, { parts, sum }]) => [M, parts[i] / sum]));
});
export { moment, shifts };
