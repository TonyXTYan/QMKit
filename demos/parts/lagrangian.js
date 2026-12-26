// Which terms of the Lagrangian are at work in the views that have no board to draw on. Nothing here draws: see lagrangian-view.js.

import { FERMIONS, VERTICES, kindOf } from "./standard-model.js";
import { LAGRANGIAN, freeOf, termsOf } from "./diagram-equation.js";
import { count } from "./loops.js";

const once = (list) => [...new Set(list)];
const ordered = (ids) => LAGRANGIAN.map((t) => t.id).filter((id) => ids.includes(id));
const boards = new WeakMap(); // the cards of a process stay the same, and to solve one takes a moment
export function termsOn(board) {
  if (!boards.has(board)) boards.set(board, termsOf(board));
  return boards.get(board);
}
/** The terms that one particle has a part in: how it travels, and all that it may meet. */
export const termsWith = (id) => ordered([freeOf(id), ...VERTICES.filter((v) => v.lines.some((l) => l.some((code) => kindOf(code).id === id))).map((v) => v.id)]);
const GLUE = ["g", "f", "ffg", "ggg", "gggg"];

/** What a view needs of the Lagrangian: { now, had, matter, note }, as plain data. `had` is what is there as well but not what the view is about, and `names` says how particles are called. */
export function needed({ view, loops, event, vertex, particle, scene, matter }, frame, names) {
  if (view === "processes") {
    const on = frame.cards.filter((_, i) => frame.on[i]).map(termsOn);
    const all = frame.cards.map(termsOn);
    const n = on.length;
    return {
      now: ordered(once(on.flatMap((o) => o.terms))), had: ordered(once(all.flatMap((o) => o.terms))), matter: once(on.flatMap((o) => o.matter)),
      note: !n ? "No diagram is left, so nothing is needed." : n === 1 ? "What this diagram needs is bright." : "What these diagrams need is bright. Point at one to see its own part.",
    };
  }
  if (view === "loops") return { now: ordered(["A", "f", "ffA"]), had: [], matter: ["e"], note: loops > 1 ? `Three terms are enough for all ${count(loops).toLocaleString("en-AU")} diagrams.` : "Three terms are enough, here and for any number of loops." };
  if (view === "nucleons") {
    if (event === "pion") return { now: ordered(GLUE), had: [], matter: ["u", "d"], note: "The strong force alone. What it does between quarks also holds a proton to a neutron." };
    const [now, matter] = event === "hit" ? [["A", "f", "ffA"], ["e", "u", "d"]] : [["W", "f", "ffW"], ["d", "u", "e", "ve"]];
    return { now: ordered(now), had: ordered(GLUE), matter, note: "What happens here is bright. Paler is the strong force, which holds the quarks together all the while." };
  }
  if (view === "vertices") {
    const ids = frame.line.map((code) => kindOf(code).id);
    return { now: ordered(once([vertex, ...frame.line.map(freeOf)])), had: [], matter: once(ids.filter((id) => FERMIONS.includes(id))), note: "Each vertex is one term, and each of its lines has one that says how it travels. Press a term to see its vertex." };
  }
  if (view === "mirror") {
    if (scene !== "one") return { now: ordered(["W", "f", "ffW"]), had: [], matter: scene === "muon" ? ["m", "vm", "e", "ve"] : ["d", "u", "e", "ve"], note: "The W's term takes the left half of each field alone. The world in the mirror would need one that takes the right half, and there is none." };
    const all = termsWith(matter).filter((id) => id !== "ffH");
    return { now: ordered(["ffZ", "ffW"]), had: all, matter: [matter], note: "Bright are the two terms that tell left from right. The paler ones do not." };
  }
  if (view === "particles") {
    const now = termsWith(particle);
    return { now, had: [], matter: FERMIONS.includes(particle) ? [particle] : [], note: `All that the ${names[particle]} has a part in: how it travels, and ${now.length - 1} of the ${VERTICES.length} ways to meet.` };
  }
  return null;
}
