// The colour schemes of demos/universe.js, with the hues and the names of the Standard Model lab: what each state of a particle and each force is coloured by. The hues are in
// kit/style.js, and here they are no phases. What a scheme can't tell stays grey.

import { SANS, polyline } from "../kit/draw.js";

const { abs, ceil, min } = Math;
/** The settings, each with its words. There is none by generation, as here all copies of a particle are one. */
export const SCHEMES = [["plain", "None"], ["particles", "By particle"], ["forces", "By force"], ["charge", "By electric charge"]];

// --- what is inside a particle ----------------------------------------------------------------------------------------------------
// A state is { colour, Q }: whether it has the three colours, 0 for none, 1 as a quark has them and 2 in another way, and its electric charge.
const [NONE, QUARK, OTHER] = [0, 1, 2];
const list = (n, colour, Q) => Array.from({ length: n }, () => ({ colour, Q }));
const minus = (states) => states.map(({ colour, Q }) => ({ colour, Q: -Q }));
const joined = (a, b, sign, both) => ({ colour: a.colour && b.colour ? both : a.colour || b.colour, Q: a.Q + sign * b.Q });
/** The states of a representation of SU(N), from those of its smallest: two of them at once with or without order, or one and the mirror image of another. */
function inside(base, dim, strong) {
  const n = base.length;
  if (dim === n) return base;
  if (dim === (n * (n - 1)) / 2) return base.flatMap((a, i) => base.slice(0, i).map((b) => joined(a, b, 1, strong ? OTHER : QUARK)));
  if (dim === (n * (n + 1)) / 2) return base.flatMap((a, i) => base.slice(0, i + 1).map((b) => joined(a, b, 1, OTHER)));
  return dim === n * n - 1 ? base.flatMap((a) => base.map((b) => joined(a, b, -1, OTHER))).slice(0, -1) : null; // the last is one of those without a charge
}
/** Where our forces are in a larger one: three colours and a lepton in SU(4), and in SU(5) three colours and the two states that the weak force turns into each other. */
const FOUR = [...list(3, QUARK, 1 / 6), ...list(1, NONE, -1 / 2)];
const FIVE = [...list(3, QUARK, -1 / 3), ...list(1, NONE, 1), ...list(1, NONE, 0)];
function carried({ name, kind }, { dim, barred }) {
  const n = Number(kind.match(/^SU\((\d+)\)$/u)?.[1]);
  const base = name === "colour" ? n > 2 && list(n, QUARK, 0) : name === "four" && n === 4 ? FOUR : name === "one" && n === 5 ? FIVE : null;
  if (base) {
    const states = inside(base, dim, name === "colour");
    return states && barred ? minus(states) : states;
  }
  if (["weak", "L", "R"].includes(name) && n === 2) return Array.from({ length: dim }, (_, k) => ({ colour: NONE, Q: (dim - 1) / 2 - k }));
  if (name !== "one" || kind !== "SO(10)") return null;
  if (dim === 10) return [...FIVE, ...minus(FIVE)];
  const family = [...inside(FIVE, 10), ...minus(FIVE), ...list(1, NONE, 0)];
  return dim === 16 ? (barred ? minus(family) : family) : null;
}
/** What is to be added to these for the electric charge, or null where nothing says which of the charges it is: Q itself, T₃ + Y, or both T₃ and half of B − L. */
function rest(field, forces) {
  const has = (name, kind) => forces.some((f) => f.name === name && f.kind === kind);
  const of = (name) => field.charges[name]?.value ?? 0;
  if (!field.charges && forces.some((f) => f.abelian)) return null; // one that is still in the tray has no charge yet
  if (has("Q", "U(1)")) return of("Q");
  if (has("weak", "SU(2)") && has("Y", "U(1)")) return of("Y");
  if (has("L", "SU(2)") && has("R", "SU(2)")) return has("BL", "U(1)") ? of("BL") / 2 : has("four", "SU(4)") ? 0 : null;
  return has("one", "SU(5)") || has("one", "SO(10)") ? 0 : null;
}
/**
 * The states of a field as { colour, Q }, those of the first force running fastest, as its dots are drawn. `colour` is null where a force has something that this doesn't know, and `Q`
 * where nothing says what the electric charge is.
 */
export function statesOf(field, forces) {
  const more = rest(field, forces);
  let all = [{ colour: NONE, Q: 0 }];
  let sure = true;
  for (const rep of field.reps) {
    const own = carried(forces.find((f) => f.name === rep.force), rep);
    if (!own) sure = false;
    const those = own ?? list(rep.dim, NONE, 0);
    all = those.length * all.length > 400 ? (sure = false, all) : those.flatMap((b) => all.map((a) => joined(a, b, 1, OTHER)));
  }
  // Rounded to the sixtieths that a hand can reach, so that 2/3 is 2/3 however it was added up.
  return all.map(({ colour, Q }) => ({ colour: sure ? colour : null, Q: sure && more !== null ? Math.round((Q + more) * 5040) / 5040 : null }));
}

// --- the schemes -------------------------------------------------------------------------------------------------------------------
const LIKE = { Y: 0, Q: 0, BL: 0, colour: 1, four: 1, weak: 2, L: 2, R: 2 }; // which force of ours each is, as a place in `carriers`
/** The kind of matter as a place in `matter`, or null for what ours has not: something without colour and with half an electron's charge, say. */
const kind = ({ colour, Q }) => (colour === QUARK ? 0 : colour !== NONE ? null : { 0: 2, 1: 1 }[Q === null ? "" : abs(Q)] ?? null);
const third = (Q) => min(ceil(3 * abs(Q) - 1e-9), 3);
/** The forces with their colours for the key. Those that share one are named together. */
function forceKey(forces, hue, ink) {
  const by = new Map();
  for (const f of forces) by.set(hue(f.name) ?? ink, [...(by.get(hue(f.name) ?? ink) ?? []), f.short]);
  return [...by].map(([colour, names]) => [colour, names.length > 1 ? `${names.slice(0, -1).join(", ")} and ${names.at(-1)}` : names[0]]);
}
const PLAIN = { matter: ["a", "b", "c"], carriers: ["d", "e", "f", "g"], steps: ["h", "i", "j"], bar: "k", ink: "l" }; // to measure a key without a style
/**
 * A scheme in a style, for one of the three pictures, or null for none: `states(field)` the colour of each state or null for all, `force(name)` that of a force or null, `felt` whether
 * marks show what feels which force, and the key as [[colour, words], …], empty where nothing in the picture has a colour.
 */
export function huesOf({ params: { colours, show }, frame: { forces }, theme = PLAIN }) {
  const { matter, carriers, steps, bar, ink } = theme;
  const force = (name) => carriers[LIKE[name]] ?? null;
  const states = (f, by) => { const all = statesOf(f, forces).map(by); return all.some((it) => it) ? all : null; };
  const named = () => forceKey(forces, force, ink);
  if (colours === "particles") {
    const those = [[matter[0], "quarks"], [matter[1], "charged leptons"], [matter[2], "neutrinos"], [carriers[3], "scalars"]];
    return { force, states: (f) => states(f, f.scalar ? () => carriers[3] : (s) => matter[kind(s)] ?? null), key: show === "forces" ? named() : show === "lagrangian" ? [...those, ...named()] : those };
  }
  if (colours === "forces") return { force, states: () => null, felt: true, key: named() };
  if (colours !== "charge") return null;
  return {
    force: () => null, states: (f) => states(f, ({ Q }) => (Q === null ? null : [bar, ...steps][third(Q)])),
    key: show === "forces" ? [] : [[bar, "no electric charge"], [steps[0], "up to ⅓"], [steps[1], "up to ⅔"], [steps[2], "1 (an electron's) or more"]],
  };
}
/** The one colour that all states have, or null. */
export const single = (all) => (all?.every((it) => it && it === all[0]) ? all[0] : null);
/** The states as stripes: [[colour or null, how many], …]. */
export function stripes(all) {
  const by = new Map();
  for (const it of all) by.set(it, (by.get(it) ?? 0) + 1);
  return [...by];
}

// --- the key -----------------------------------------------------------------------------------------------------------------------
const ROW = 17;
/** The key in rows no wider than `wide`. The words are taken as wide as they can get, so that a still and a page agree. */
function rowsOf(key, wide) {
  let [x, row] = [0, 0];
  return key.map(([colour, name]) => {
    const w = 38 + 6.3 * name.length;
    if (x && x + w > wide) [x, row] = [0, row + 1];
    x += w;
    return [colour, name, x - w, row];
  });
}
/** How much height the key takes under a picture. */
export function keyHigh(state) {
  const key = huesOf({ ...state, theme: undefined })?.key;
  return key?.length ? ROW * (rowsOf(key, state.w - 24).at(-1)[3] + 1) + 6 : 0;
}
export function drawKey(c, x, y, wide, { key }, theme) {
  c.font = `11.5px ${SANS}`;
  c.textAlign = "left";
  for (const [colour, name, at, row] of rowsOf(key, wide)) {
    const mid = y + ROW * (row + 0.5);
    polyline(c, [[x + at, mid], [x + 16 + at, mid]], colour, 3);
    c.fillStyle = theme.soft;
    c.fillText(name, x + 22 + at, mid + 4);
  }
}
