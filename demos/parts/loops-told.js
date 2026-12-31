// What the view of loops in the Standard Model lab shows at one moment, and says about it.

import { KINDS, SEVEN, TWO, among, count, diagrams, kindOfTwo, seven, turning } from "./loops.js";
import { MOMENT } from "./rates.js";
import { ALPHA, kindOf } from "./standard-model.js";
import { solve } from "./feynman-sandbox.js";
import { gridFor, risen, RISE } from "./loops-view.js";
import { chosen } from "../kit/define.js";

const { PI, abs, floor, log10 } = Math;
const COUNTS = [1, 2, 3, 4, 5].map(count);
const fixed = (v, n = 4) => `${v < 0 ? "−" : ""}${abs(v).toFixed(n)}`;
const many = (n) => n.toLocaleString("en-AU");
const raised = (n) => [...String(n)].map((d) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[d] ?? "⁻").join("");
const power = (v) => {
  if (!v) return "0";
  const n = floor(log10(abs(v)));
  return n > -3 && n < 3 ? `${v < 0 ? "−" : ""}${+abs(v).toPrecision(4)}` : `${fixed(v / 10 ** n, 2)} × 10${raised(n)}`;
};
const list = (names) => (names.length < 2 ? names.join("") : `${names.slice(0, -1).join(", ")} and ${names.at(-1)}`);

/** `u` is how many seconds this number of loops has been on show, and `picked` a diagram that a hand has picked, or null. */
export function loopsFrame({ loops, gauge, soft, diagrams: left, strength }, u, picked) {
  const all = COUNTS[loops - 1];
  const up = loops > 2 ? risen(loops, all, u) : all;
  const picks = chosen(left).map(Number);
  const on = SEVEN.map((_, i) => picks.includes(i + 1));
  const each = seven(gauge, soft);
  const sum = each.reduce((s, v, i) => s + (on[i] ? v : 0), 0);
  const wander = u > RISE(loops) ? floor((floor((u - RISE(loops)) / 2.4) * 0.6180339887 + 0.37) % 1 * all) : up - 1;
  return {
    loops, counts: COUNTS, up, grid: gridFor(up, all), open: loops > 2 ? diagrams(loops).findIndex((d) => d.rings.length) : 0, pick: picked === null ? wander : Math.min(picked, up - 1),
    on, each, said: each.map((v) => fixed(v)), sum, total: fixed(sum),
    terms: MOMENT.map(([c], i) => c / (PI * strength) ** (i + 1)),
  };
}
/** Whether what is left in is the same in every gauge: crossed goes with ladder, and each corner with one on the line. */
const free = (on) => on[0] === on[1] && on[2] + on[3] === on[4] + on[5];
const NAMES = { crossed: "the crossed one", ladder: "the ladder", corner: "a corner", self: "one on the line", pair: "the one with a pair" };

export function tellLoops(f, p) {
  const { loops, on, sum, terms } = f;
  const usual = abs(p.strength * ALPHA - 1) < 1e-3;
  const so = terms.slice(0, loops).reduce((a, b) => a + b, 0);
  if (loops === 2) {
    const every = on.every(Boolean);
    const out = SEVEN.filter((_, i) => !on[i]).map(({ kind }) => NAMES[kind]);
    let story;
    if (!on.some(Boolean)) story = "With none of them left there is nothing to add.";
    else if (!every && free(on)) story = `Without ${list(out)} the rest still gives the same in every gauge. So these hang together among themselves, but nature adds all seven.`;
    else if (!every) story = `Without ${list(out)} the sum moves with the gauge. A number that depends on how you write light down cannot be anything that happens, so nothing was measured that way.`;
    else if (abs(p.gauge - 3) < 0.02) story = "In this gauge soft photons do no harm, so the mass that was lent to the photon drops out of every single one. The sum is what it was.";
    else story = "Seven diagrams. What each gives depends on the gauge, one of the ways to write light down. What they give together does not. Move the gauge and watch: the grey lines swing about, and the sum stands still.";
    const [crossed, ladder, corner, , self, , pair] = f.each;
    return {
      story, figure: [fixed(sum, 6), every ? "times $(\\alpha/\\pi)^2$, in every gauge" : `times (α/π)², in the gauge ξ = ${+p.gauge.toFixed(2)}`],
      key: "Press a diagram to leave it out, and again to put it back. The bar under each is what it gives. The small chart puts the seven end to end.",
      rows: [["Crossed", fixed(crossed, 5)], ["Ladder", fixed(ladder, 5)], ["Corner, twice", fixed(corner, 5)], ["On the line, twice", fixed(self, 5)], ["With a pair", fixed(pair, 5)], ["The sum as known since 1957", fixed(TWO, 5)]],
    };
  }
  const least = terms.reduce((b, v, i) => (abs(v) < abs(terms[b]) ? i : b), 0);
  const all = f.counts[loops - 1];
  const stories = [
    "One loop: the electron sends out a photon, meets the magnet and takes the photon back. Julian Schwinger worked it out in 1948, and it comes to α/2π. It makes the electron a stronger magnet by a little over one part in a thousand.",
    null, "72 diagrams with three loops, all of them on the wall. It took until 1996 to work every one out exactly.", "891 diagrams with four loops. Stefano Laporta spent some twenty years on them, and in 2017 had their sum to 1,100 digits.",
    `12,672 diagrams with five loops, and every one is drawn here. Nobody has a formula for them. Computers add them up number by number, and together they change the electron's magnetism by four parts in ten trillion.`,
  ];
  let story = stories[loops - 1];
  if (!usual && p.strength < 1.2) story = `With electricity this strong a further loop no longer makes a term smaller, ${least < 4 ? `at the latest after ${least + 1}` : "as far as anyone has counted"}. More diagrams would only make the answer worse. For quarks and gluons at low energy it is like that.`;
  else if (!usual) story = `With 1/α = ${+p.strength.toPrecision(3)} each loop counts for ${p.strength * ALPHA < 1 ? "more" : "less"} than it does in nature. The number of diagrams stays the same.`;
  return {
    story, figure: loops === 1 ? [so.toFixed(8), "a, with one loop"] : [many(f.up), `diagrams with ${loops} loops`],
    key: loops === 1 ? "Press a number at the top for more loops." : "Press the wall to look at a diagram. The pale ones, at the end, have closed electron loops as well. The large chart has the number of diagrams going up, and what they give together going down.",
    rows: [
      ["Along a single electron line", loops > 2 ? many(f.open) : null], ["With closed electron loops", loops > 2 ? many(all - f.open) : null],
      ["All of them together add", power(terms[loops - 1])], ["a so far", so.toPrecision(loops > 2 ? 12 : 6)],
      ["Diagrams with one loop more", many(count(loops + 1))], ["Each loop would count for more from about", `loop ${many(turning(1 / p.strength))}`],
    ],
  };
}
// --- in the sandbox -------------------------------------------------------------------------------------------------------------
/**
 * What a board has to do with the magnetism of an electron, a muon or a tau, or null: { who, loops } and
 *   part   "outside" if a loop only sits on a line that comes in or goes out, "odd" for a closed loop with an odd number of photons
 *   index  or else which of all diagrams with so many loops it is
 *   kind   and with two loops, which of the seven
 */
export function magnetOn(board) {
  const { vertices, joins } = board;
  if (vertices.length < 3 || vertices.length % 2 === 0 || vertices.some((v) => v.kind !== "ffA")) return null;
  const got = solve(board);
  const who = got && kindOf(got[vertices[0].id][0]);
  if (who?.kind !== "lepton" || !vertices.every((v) => kindOf(got[v.id][0]) === who)) return null;
  const inner = new Set(vertices.map((v) => v.id));
  const mates = new Map(joins.filter((j) => j.every(([id]) => inner.has(id))).flatMap(([a, b]) => [[a.join(), b], [b.join(), a]]));
  const lone = [0, 1, 2].map((i) => vertices.filter((v) => !mates.has(`${v.id},${i}`)).map((v) => v.id));
  if (lone.some((ends) => ends.length !== 1)) return null; // one that comes in, one that goes out, one photon
  const seen = new Set();
  const follow = (from) => {
    const path = [];
    for (let at = from; at && !seen.has(at); at = mates.get(`${at},1`)?.[0]) {
      seen.add(at);
      path.push(at);
    }
    return path;
  };
  const along = follow(lone[0][0]);
  const rings = vertices.flatMap((v) => (seen.has(v.id) ? [] : [follow(v.id)]));
  const it = { who: { e: "electron", m: "muon", l: "tau" }[who.id], loops: (vertices.length - 1) / 2 };
  if (rings.some((r) => r.length % 2)) return { ...it, part: "odd" };
  const found = among({ along, rings, mate: new Map(vertices.map((v) => [v.id, mates.get(`${v.id},2`)?.[0] ?? null])) });
  if (!found) return { ...it, part: "outside" };
  return { ...it, index: found.index, kind: found.n === 2 ? kindOfTwo(diagrams(2)[found.index]) : null };
}
const SAID = {
  crossed: "the two photons cross", ladder: "one photon inside the other, and the magnet inside both", corner: "a photon that spans one corner of the other", self: "one photon inside the other, beside the magnet",
  pair: "for a while the photon is a pair, matter and antimatter",
};
/** What the sandbox says of such a board: { story, figure, rows }. */
export function tellMagnet(it, { gauge, soft }) {
  const { who, loops, part, index, kind } = it;
  const all = count(loops);
  if (part === "odd") return { story: "This closed loop has an odd number of photons on it. The same loop run the other way round gives just the opposite, so the two take each other away and nobody counts them.", figure: ["0", "together with its mirror image"], rows: [] };
  if (part) return { story: `The loops here do not go round the magnet, or not all of them. A part that hangs on a line outside by a single line belongs to that line: it is in the mass and the charge that are measured, or in the photon itself. So this is not one of the ${all === 1 ? "diagrams" : `${many(all)} diagrams`} of the magnetism.`, figure: null, rows: [] };
  const name = `the ${who}'s magnetism`;
  if (loops === 1) return { story: `One loop round the magnet: this is Schwinger's diagram of 1948, and the only one. It makes the ${who} a stronger magnet by a little over one part in a thousand.`, figure: ["α/2π", `= ${(ALPHA / (2 * PI)).toFixed(8)}, what it adds to ${name}`], rows: [] };
  if (loops > 2) return { story: `This is number ${many(index + 1)} of the ${many(all)} diagrams with ${loops} loops for ${name}. The lab has no number for it alone, only for all of them together.`, figure: [`${many(index + 1)}`, `of ${many(all)} diagrams with ${loops} loops`], rows: who === "electron" ? [["All of them together", `${fixed(MOMENT[loops - 1][0], 3)} $(\\alpha/\\pi)${raised(loops)}$`]] : [] };
  const value = KINDS[kind].value(gauge, -Math.log(soft));
  const twice = kind === "corner" || kind === "self";
  return {
    story: `One of the seven with two loops for ${name}: ${SAID[kind]}. ${kind === "pair" ? "It is the only one of them whose number is the same in every gauge." : `By itself its number depends on the gauge${twice ? " and on the tiny mass lent to the photon" : ""}.`} Only all seven together can be measured. See them side by side in the view called Loops.`,
    figure: [fixed(value), kind === "pair" ? "times $(\\alpha/\\pi)^2$, in every gauge" : `times (α/π)², in the gauge ξ = ${gaugeText(gauge)}`],
    rows: [["In units of 1", power(value * (ALPHA / PI) ** 2)], ["Mass lent to the photon", twice ? softText(soft).replace("electron", who) : null], ["Its mirror image gives", twice ? "the same" : null], ["All seven together", `${fixed(TWO)} $(\\alpha/\\pi)^2$`]],
  };
}

export const gaugeText = (v) => `${+v.toFixed(2)}${{ 0: ", Landau's", 1: ", Feynman's", 3: ", Yennie's" }[+v.toFixed(2)] ?? ""}`.replace("-", "−");
export const softText = (v) => `1/${many(+(1 / v).toPrecision(2))} of the electron's`;

