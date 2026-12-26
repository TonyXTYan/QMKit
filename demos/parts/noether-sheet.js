// What stands on the sheet of the Noether lab: the words for the polynomials of noether.js, and the state of each term. law-sheet.js sets them and moves them.

import { FLOORS, TERMS, lawIn, lawOf } from "./noether.js";
import { drawSheet, letter, plain } from "./law-sheet.js";

const { abs, min } = Math;

// --- from polynomials to words ---------------------------------------------------------------------------------------------------
const FRONT = ["m", "k", "s", "A", "F", "a", "q", "Ω", "u", "ω"]; // constants in the order they are written, then the variables
const ORDER = [...FRONT, "r", "x", "y", "ṙ", "φ̇", "ẋ", "ẏ", "φ", "t"];
const HALVES = { 0.5: "½", 0.25: "¼", 1.5: "3⁄2" };
const product = (c, p, alone) => [
  ...(c === 1 && !alone ? [] : [plain(HALVES[c] ?? String(c))]),
  ...ORDER.filter((s) => p[s]).map((s) => letter(s, p[s])),
];
/** The factor that all pieces share, and what is left of each. */
function shared(pieces) {
  const c = pieces.every((it) => abs(it.c) === abs(pieces[0].c)) ? abs(pieces[0].c) : 1;
  const p = {};
  for (const s of Object.keys(pieces[0].p)) {
    const n = min(...pieces.map((it) => it.p[s] ?? 0));
    if (n > 0) p[s] = n;
  }
  const rest = pieces.map((it) => ({ ...it, c: it.c / c, p: Object.fromEntries(Object.entries(it.p).map(([s, n]) => [s, n - (p[s] ?? 0)]).filter(([, n]) => n)) }));
  return { c, p, rest };
}
function wave({ f, of }) {
  const { c, p, rest } = shared(of);
  const inner = rest.flatMap((it, i) => [...(i || it.c < 0 ? [plain(it.c < 0 ? (i ? " − " : "−") : " + ")] : []), ...product(1, it.p, false), letter(it.v)]);
  const front = product(c, p, false);
  return [plain(` ${f} `), ...front, ...(rest.length > 1 ? [plain("("), ...inner, plain(")")] : inner)];
}
/** A polynomial as `{ minus, words }`, with its sign apart. */
export function written(poly) {
  if (!poly.length) return { minus: false, words: [plain("0")] };
  const sorted = [...poly].sort((a, b) => (b.c > 0) - (a.c > 0));
  if (sorted.length > 1 && !sorted.every((it) => abs(it.c) === abs(sorted[0].c))) { // nothing to take out
    return { minus: sorted[0].c < 0, words: sorted.flatMap((it, i) => [...(i ? [plain(it.c < 0 ? " − " : " + ")] : []), ...written([{ ...it, c: abs(it.c) }]).words]) };
  }
  const { c, p, rest } = shared(sorted);
  const minus = rest[0].c < 0;
  if (rest.length === 1) return { minus, words: [...product(c, p, !Object.keys(p).length && !rest[0].w), ...(rest[0].w ? wave(rest[0].w) : [])] };
  const inner = rest.flatMap((it, i) => [...(i ? [plain((it.c < 0) !== minus ? " − " : " + ")] : []), ...product(abs(it.c), it.p, false), ...(it.w ? wave(it.w) : [])]);
  return { minus, words: [...product(c, p, false), plain("("), ...inner, plain(")")] };
}
/** The same as plain text, for tests and for people who cannot see it. */
export const asText = (poly) => {
  const { minus, words } = written(poly);
  return `${minus ? "−" : ""}${words.map((w) => `${w.name ?? w.s}${({ 2: "²", 3: "³" })[w.up] ?? ""}`).join("")}`.replace(/\s+/g, " ").trim();
};

// --- the names of things ---------------------------------------------------------------------------------------------------------
/** What each law keeps: how it is written, and its name. */
export const QUANTITY = {
  bowl: { move: { words: [{ s: "L", it: true, low: "z" }], name: "Angular momentum", unit: "J s" }, wait: { words: [{ s: "E", it: true }], name: "Energy", unit: "J" }, both: { name: "Energy − Ω × angular momentum", unit: "J" } },
  valley: { move: { words: [{ s: "p", it: true, low: "x" }], name: "Momentum along the valley", unit: "N s" }, wait: { words: [{ s: "E", it: true }], name: "Energy", unit: "J" }, both: { name: "Energy − u × momentum", unit: "J" } },
};
export function quantityWords(floor, which, moving) {
  const all = QUANTITY[floor];
  if (which !== "both") return all[which].words;
  if (!moving) return all.wait.words;
  return [plain("("), ...all.wait.words, plain(" − "), letter(FLOORS[floor].rate), ...all.move.words, plain(")")];
}
const CALLED = { motion: "motion", floor: { bowl: "bowl", valley: "valley" }, pattern: { bowl: "squash", valley: "bumps" }, pulse: "breathing", tilt: "tilt" };
export const calledTerm = (floor, id) => CALLED[id][floor] ?? CALLED[id];
// The signs are those of the law, whose quantity is E and not −E, so what is asked there is what an earlier start does.
const ASKS = {
  bowl: { move: ["Turn the ball's path a little", "angular momentum"], wait: ["Send the ball a little earlier", "energy"], both: ["Send it earlier, and turned back to match", "combination"] },
  valley: { move: ["Shift the ball's path a little", "momentum"], wait: ["Send the ball a little earlier", "energy"], both: ["Send it earlier, and shifted back to match", "combination"] },
};

/** Draws the Lagrangian, what the symmetry changes in it, and its law. */
export function drawLaw(c, box, theme, { frame, symmetry }) {
  const { floor, seen, t } = frame;
  const which = lawIn(symmetry);
  const { moving } = seen;
  const { u } = FLOORS[floor];
  const now = seen.laws[which];
  const ages = (it) => t - (it.at ?? -Infinity);
  const shown = TERMS.filter((id) => seen.terms[id].is || ages(seen.terms[id]) < 0.8); // those that are there, and those on their way out
  const law = lawOf(floor, which, shown, moving);
  const columns = law.terms.map(({ id, l, parts, sum }, i) => {
    const age = ages(seen.terms[id]);
    const there = seen.terms[id].is;
    // With two moves at once, what one gives the other takes.
    const pair = parts.length === 2 && !sum.length;
    return { id, i, called: calledTerm(floor, id), ...written(l), pair, pieces: parts.map(({ poly }) => written(poly)), change: written(sum), guilty: sum.length > 0, there, age, since: there ? ages(now.terms[id]) : age };
  });
  const kept = now.kept.is;
  const v = frame.rate[which];
  const [ask, rateOf] = ASKS[floor][which === "both" && !moving ? "wait" : which];
  const quantity = quantityWords(floor, which, moving);
  const parts = law.terms.filter((it) => seen.terms[it.id].is).flatMap((it) => it.charge.map(({ poly }) => written(poly)));
  const unit = { move: floor === "bowl" ? "J" : "N", wait: "W", both: "W" }[which];
  return drawSheet(c, box, theme, {
    columns, quantity, kept, age: ages(now.kept),
    lit: which === "move" ? [u] : which === "wait" ? ["t"] : [u, "t"],
    ask: `${ask}: each term changes by`,
    adds: `Added up, that is how fast the ${rateOf} changes`,
    says: kept ? "so it stays the same, for ever" : `now ${v < -0.005 ? "−" : ""}${abs(v).toFixed(2)} ${unit}`,
    made: [...(which === "both" && moving ? quantity.slice(1, -1) : quantity), plain(" = "), ...parts.flatMap((p, i) => [plain(p.minus ? (i ? " − " : "−") : i ? " + " : ""), ...p.words])],
  });
}
