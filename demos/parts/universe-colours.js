// The colour schemes of demos/universe.js, with the hues and the names of the Standard Model lab: what each state of a particle and each force is coloured by. The hues are in
// kit/style.js, and here they are no phases. What a scheme can't tell stays grey.

import { SANS, polyline } from "../kit/draw.js";
import { Fraction } from "../../js/gauge.js";

const { abs, ceil, max, min } = Math;
/** The settings, each with its words. There is none by generation, as here all copies of a particle are one. */
export const SCHEMES = [["plain", "None"], ["particles", "By particle"], ["forces", "By force"], ["charge", "By electric charge"]];

// --- what is inside a particle ----------------------------------------------------------------------------------------------------
// A state is { colour, six, odd }: whether it has the three colours, 0 for none, 1 as a quark has them and 2 in another way, six times what its place in the representations adds to its
// electric charge, which is whole, and whether no particle of ours sits in such a representation.
const [NONE, QUARK, OTHER] = [0, 1, 2];
const list = (n, colour, six) => Array.from({ length: n }, () => ({ colour, six, odd: false }));
const minus = (states) => states.map((s) => ({ ...s, six: -s.six }));
const joined = (a, b, sign, both, odd = false) => ({ colour: a.colour && b.colour ? both : a.colour || b.colour, six: a.six + sign * b.six, odd: odd || a.odd || b.odd });
/** The states of a representation of SU(N), from those of its smallest: two of them at once with or without order, or one and the mirror image of another. */
function inside(base, dim, strong) {
  const n = base.length;
  if (dim === n) return base;
  if (dim === (n * (n - 1)) / 2) return base.flatMap((a, i) => base.slice(0, i).map((b) => joined(a, b, 1, strong ? OTHER : QUARK)));
  if (dim === (n * (n + 1)) / 2) return base.flatMap((a, i) => base.slice(0, i + 1).map((b) => joined(a, b, 1, OTHER, true)));
  return dim === n * n - 1 ? base.flatMap((a) => base.map((b) => joined(a, b, -1, OTHER, true))).slice(0, -1) : null; // the last is one of those without a charge
}
/** Where our forces are in a larger one: three colours and a lepton in SU(4), and in SU(5) three colours and the two states that the weak force turns into each other. */
const FOUR = [...list(3, QUARK, 1), ...list(1, NONE, -3)];
const FIVE = [...list(3, QUARK, -2), ...list(1, NONE, 6), ...list(1, NONE, 0)];
const WEAK = ["weak", "L", "R"];
function carried({ name, kind }, { dim, barred }) {
  const n = Number(kind.match(/^SU\((\d+)\)$/u)?.[1]);
  const base = name === "colour" ? n > 2 && list(n, QUARK, 0) : name === "four" && n === 4 ? FOUR : name === "one" && n === 5 ? FIVE : null;
  if (base) {
    const states = inside(base, dim, name === "colour");
    return states && barred ? minus(states) : states;
  }
  if (WEAK.includes(name) && n === 2) return Array.from({ length: dim }, (_, k) => ({ colour: NONE, six: 3 * (dim - 1 - 2 * k), odd: dim > 2 }));
  if (name !== "one" || kind !== "SO(10)") return null;
  if (dim === 10) return [...FIVE, ...minus(FIVE)];
  const family = [...inside(FIVE, 10), ...minus(FIVE), ...list(1, NONE, 0)];
  return dim === 16 ? (barred ? minus(family) : family) : null;
}
/** What is to be added to these for the electric charge, as a fraction, or null where nothing says which of the charges it is: Q itself, T₃ + Y, or both T₃ and half of B − L. */
function rest(field, forces) {
  const has = (name, kind) => forces.some((f) => f.name === name && f.kind === kind);
  const of = (name) => Fraction.of(field.charges[name].text);
  if (!field.charges && forces.some((f) => f.abelian)) return null; // one that is still in the tray has no charge yet
  if (has("Q", "U(1)")) return of("Q");
  if (has("weak", "SU(2)") && has("Y", "U(1)")) return of("Y");
  if (has("L", "SU(2)") && has("R", "SU(2)")) return has("BL", "U(1)") ? of("BL").over(2) : has("four", "SU(4)") ? Fraction.of(0) : null;
  return has("one", "SU(5)") || has("one", "SO(10)") ? Fraction.of(0) : null;
}
/**
 * The states of a field as { colour, Q, step, kind }, those of the first force running fastest, as its dots are drawn. `colour` is null where a force has something that this doesn't
 * know. `Q` is the electric charge, or null where nothing says what it is, and `step` its size: 0 for none at all, 1 for up to a third, 2 for up to two thirds and 3 for more. `kind` is
 * a place in MATTER for what is as our matter is, or null: something in the representations that ours has, with a quark's colours, or without colour and with the charge of a lepton.
 */
export function statesOf(field, forces) {
  const more = rest(field, forces);
  let all = [{ colour: NONE, six: 0, odd: field.reps.filter((r) => WEAK.includes(r.force)).length > 1 }];
  let sure = true;
  for (const rep of field.reps) {
    const own = carried(forces.find((f) => f.name === rep.force), rep);
    if (!own) sure = false;
    const those = own ?? list(rep.dim, NONE, 0);
    all = those.length * all.length > 400 ? (sure = false, all) : those.flatMap((b) => all.map((a) => joined(a, b, 1, OTHER)));
  }
  const charges = new Map(); // exact, as a file can hold a charge that is nearly 0
  const charge = (six) => {
    if (!charges.has(six)) {
      const q = more.plus(`${six}/6`);
      const size = 3 * abs(Number(q));
      charges.set(six, { Q: Number(q), step: q.zero ? 0 : min(max(ceil(size - 1e-9), 1), 3), lepton: q.zero ? 2 : q.is(1) || q.is(-1) ? 1 : null });
    }
    return charges.get(six);
  };
  const none = { Q: null, step: null, lepton: null };
  const states = all.map(({ colour, six, odd }) => ({ ...(sure && more ? charge(six) : none), colour: sure ? colour : null, odd: odd || !sure }));
  const leptons = states.every((s) => s.colour !== NONE || s.lepton !== null); // a lepton's partner is one too
  return states.map(({ colour, Q, step, lepton, odd }) => ({ colour, Q, step, kind: odd ? null : colour === QUARK ? 0 : colour === NONE && leptons ? lepton : null }));
}

// --- the schemes -------------------------------------------------------------------------------------------------------------------
const LIKE = { Y: 0, Q: 0, BL: 0, colour: 1, four: 1, weak: 2, L: 2, R: 2 }; // which force of ours each is, as a place in `carriers`
const MATTER = ["quarks", "charged leptons", "neutrinos"];
/** The forces with their colours for the key. Those that share one are named together. */
function forceKey(forces, hue, ink) {
  const by = new Map();
  for (const f of forces) by.set(hue(f.name) ?? ink, [...(by.get(hue(f.name) ?? ink) ?? []), f.short]);
  return [...by].map(([colour, names]) => [colour, names.length > 1 ? `${names.slice(0, -1).join(", ")} and ${names.at(-1)}` : names[0]]);
}
const PLAIN = { matter: ["a", "b", "c"], carriers: ["d", "e", "f", "g"], steps: ["h", "i", "j"], bar: "k", ink: "l", soft: "m" }; // to measure a key without a style
/** What dark matter of each kind is, for the scheme by particle, and what it feels besides gravity, for that by force: the group and the place of a hue, or null for none, and words. */
const ODD = [null, "dark matter, no kind that we have"]; // as such a particle is grey in the other pictures too
const FEELS = [["carriers", 2], "dark matter feels the weak force"];
const ALONE = [null, "dark matter feels only gravity"];
const DARKS = {
  triplet: [ODD, FEELS], doublet: [[["matter", 2], "dark matter, neutral as a neutrino"], FEELS], sterile: [[["matter", 2], "dark matter, a neutrino"], ALONE], axion: [[["carriers", 3], "dark matter, a scalar"], [null, "dark matter feels hardly more than gravity"]],
  portal: [[["carriers", 3], "dark matter, a scalar"], [["carriers", 3], "dark matter meets the Higgs field"]], hidden: [ODD, [null, "dark matter feels a force of its own"]],
};
/**
 * A scheme for a galaxy that turns: `shines` the colour of its stars and its gas, `dark` that of its halo, or null for grey, and the key. Quarks stand
 * for the protons and neutrons that stars and gas consist of, though most of that weight is energy of the strong force and not mass of quarks.
 * They shine as they feel the electromagnetic force, and have charged particles inside, though each has no charge as a whole.
 */
function galaxyHues(colours, galaxy, theme) {
  const { matter, carriers, steps, bar, soft } = theme;
  const [shines, words] = { particles: [matter[0], "stars and gas, made of quarks"], forces: [carriers[0], "stars and gas shine by the electromagnetic force"], charge: [steps[2], "stars and gas have charges inside"] }[colours] ?? [];
  if (!shines) return null;
  const halo = galaxy?.dark ? (colours === "charge" ? [["bar"], "dark matter has no electric charge"] : DARKS[galaxy.given.dark][colours === "forces" ? 1 : 0]) : null;
  const dark = !halo?.[0] ? null : halo[0][0] === "bar" ? bar : theme[halo[0][0]][halo[0][1]];
  return { shines, dark, key: [[shines, words], ...(halo ? [[dark ?? soft, halo[1]]] : [])] };
}
/**
 * A scheme in a style, for one of the three pictures, or null for none: `states(field)` the colour of each state or null for all, `force(name)` that of a force or null, `felt` whether
 * marks show what feels which force, and the key as [[colour, words], …], empty where nothing in the picture has a colour. For a galaxy it is what `galaxyHues` gives.
 */
export function huesOf({ params: { colours, show }, frame: { forces, galaxy }, theme = PLAIN }) {
  if (show === "galaxy") return galaxyHues(colours, galaxy, theme);
  if (show === "clumping") return null; // nothing there is a particle of this universe
  const { matter, carriers, steps, bar, ink } = theme;
  const force = (name) => carriers[LIKE[name]] ?? null;
  const states = (f, by) => { const all = statesOf(f, forces).map(by); return all.some((it) => it) ? all : null; };
  const named = () => forceKey(forces, force, ink);
  if (colours === "particles") {
    const those = [...MATTER.map((name, k) => [matter[k], name]), [carriers[3], "scalars"]];
    return { force, states: (f) => states(f, f.scalar ? () => carriers[3] : (s) => matter[s.kind] ?? null), key: show === "forces" || show === "groups" ? named() : show === "lagrangian" ? [...those, ...named()] : those };
  }
  if (colours === "forces") return { force, states: () => null, felt: true, key: named() };
  if (colours !== "charge") return null;
  return {
    force: () => null, states: (f) => states(f, ({ step }) => (step === null ? null : [bar, ...steps][step])),
    key: show === "forces" || show === "groups" ? [] : [[bar, "no electric charge"], [steps[0], "up to ⅓"], [steps[1], "up to ⅔"], [steps[2], "more, as an electron's"]],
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
/** How much height the key takes under a picture. Where that would leave too little for the picture, there is none. */
export function keyHigh(state) {
  const { w, h, head = 0, room = 0 } = state;
  const key = huesOf({ ...state, theme: undefined })?.key;
  const high = key?.length ? ROW * (rowsOf(key, w - 24).at(-1)[3] + 1) + 6 : 0;
  return h - head - room - 20 - high < 160 ? 0 : high;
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
