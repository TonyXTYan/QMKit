// A universe as its list of forces and fields, what can be done to that list by hand, and what follows from it. js/gauge.js does the physics; this turns its fractions into
// what a picture and a panel need, and knows the names and the presets. Nothing in here draws.
//
// A universe is a theory as js/gauge.js takes it, with a `start`: { at, inverse }, the scale in GeV at which each force has the strength 1/α.

import { Fraction, alike, anomalies, beta, crossing, group, representation, run, theory } from "../../js/gauge.js";
import { darkness, gravityOf, massText } from "./universe-dark.js";

const { PI, abs, log, log10 } = Math;

// --- names ----------------------------------------------------------------------------------------------------------------------
/** What the forces of the presets are called: in a sentence, in a list, and in the Lagrangian its boson, its coupling, its index and the sign in the covariant derivative. */
const FORCES = {
  colour: { words: "strong force", short: "strong", boson: "G", coupling: "g_s", index: "a", sign: "−" },
  weak: { words: "weak force", short: "weak", boson: "W", coupling: "g", index: "i", sign: "+" },
  Y: { words: "hypercharge", short: "Y", boson: "B", coupling: "g′", sign: "+" },
  Q: { words: "electric force", short: "Q", boson: "A", coupling: "e", sign: "+" },
  L: { words: "left-handed weak force", short: "left", boson: "L", coupling: "g_L", index: "i", sign: "+" },
  R: { words: "right-handed weak force", short: "right", boson: "R", coupling: "g_R", index: "j", sign: "+" },
  X: { words: "new force", short: "X", boson: "X", coupling: "g_X", sign: "+" },
  BL: { words: "force of B − L", short: "B−L", boson: "X", coupling: "g_X", sign: "+" },
  four: { words: "force of four colours", short: "four", boson: "G", coupling: "g_4", index: "a", sign: "−" },
  dark: { words: "dark force", short: "dark", boson: "G′", coupling: "g_d", index: "a", sign: "−" },
  one: { words: "one force", short: "one", boson: "A", coupling: "g", index: "a", sign: "−" },
};
export const forceOf = (name) => (Object.hasOwn(FORCES, name) ? FORCES[name] : { words: `force ${name}`, short: name, boson: name, coupling: `g_${name}`, index: "a", sign: "−" });
const capital = (text) => text[0].toUpperCase() + text.slice(1);
/** A list in a sentence. */
export const listed = (all) => (all.length < 2 ? all.join("") : `${all.slice(0, -1).join(", ")} and ${all.at(-1)}`);
const minus = (text) => String(text).replace("-", "−");
/** A fraction as it is read, with its sign where it is told to be a charge. */
export const said = (v, plus = false) => `${plus && Number(v) > 0 ? "+" : ""}${minus(v)}`;

// --- the presets ----------------------------------------------------------------------------------------------------------------
/** Strengths at the mass of the Z: α_s = 0.118, and 1/α = 127.95 with sin²θ = 0.2312, all in the MS-bar scheme (Particle Data Group, 2026; 1/α from its α(0) and Δα). */
export const TODAY = Object.freeze({ at: 91.1879, inverse: Object.freeze({ colour: 1 / 0.118, weak: 127.95 * 0.2312, Y: 127.95 * 0.7688 }) });
const OURS = { colour: "SU(3)", weak: "SU(2)", Y: "U(1)" };
const HIGGS = { H: { weak: "2", Y: "1/2" } };
/** A generation of matter with N colours in place of three. The charges are then the only ones, up to a factor, that leave no anomaly for the same kinds of field. */
const matter = (copies, N = 3) => ({
  q: { colour: `${N}`, weak: "2", Y: `1/${2 * N}`, copies },
  uᶜ: { colour: `${N}bar`, Y: String(Fraction.of(`${-(N + 1)}/${2 * N}`)), copies },
  dᶜ: { colour: `${N}bar`, Y: String(Fraction.of(`${N - 1}/${2 * N}`)), copies },
  ℓ: { weak: "2", Y: "-1/2", copies },
  eᶜ: { Y: 1, copies },
});
const only = (all, names) => Object.fromEntries(names.map((name) => [name, all[name]]));
const BL = { q: "1/3", uᶜ: "-1/3", dᶜ: "-1/3", ℓ: -1, eᶜ: 1 };
const withX = (copies) => Object.fromEntries(Object.entries(matter(copies)).map(([id, spec]) => [id, { ...spec, X: BL[id] }]));

/** Our own forces at another scale, one loop, everything in the Standard Model counted as light. */
const oursAt = (at) => {
  const by = log(at / TODAY.at) / (2 * PI);
  return { colour: TODAY.inverse.colour + 7 * by, weak: TODAY.inverse.weak + (19 / 6) * by, Y: TODAY.inverse.Y - (41 / 6) * by };
};
const rounded = (inverse) => Object.fromEntries(Object.entries(inverse).map(([name, v]) => [name, +v.toFixed(1)]));
/** With hypercharge made of two parts, 1/α of the one that is left follows from the others: Y = T₃ of the right-handed force + (B − L)/2. */
const split = (at, BLshare) => {
  const { colour, weak, Y } = oursAt(at);
  return rounded({ colour, L: weak, R: weak, BL: BLshare * (Y - weak) });
};

/**
 * The universes to start from: words for a list, and `make(families)`. `about` is a sentence or two on what is there to see.
 * The strengths of forces that nobody has seen are made up, or are what ours would have at that scale.
 */
export const UNIVERSES = {
  ours: {
    words: "Our universe",
    about: "Five kinds of matter and a Higgs field, three times over. Every scale is level, and for these kinds of matter hardly any other charges would do that.",
    make: (n) => ({ name: "Our universe", group: OURS, fermions: matter(n), scalars: HIGGS, start: TODAY }),
  },
  quarks: {
    words: "Only quarks: find the rest",
    about: "Quarks alone tip the scales. Which particles level them? Drag some in from the tray, and up or down to choose their charge.",
    make: (n) => ({ name: "Only quarks", group: OURS, fermions: only(matter(n), ["q", "uᶜ", "dᶜ"]), scalars: HIGGS, start: TODAY }),
  },
  gone: {
    words: "No weak force",
    about: "Quarks and electrons that feel only the strong and the electric force. Each has a mirror partner here, so all scales are level by themselves. In 2006 physicists worked out how such a universe could still have stars and chemistry.",
    make: (n) => ({
      name: "No weak force", group: { colour: "SU(3)", Q: "U(1)" },
      fermions: { u: { colour: "3", Q: "2/3", copies: n }, uᶜ: { colour: "3bar", Q: "-2/3", copies: n }, d: { colour: "3", Q: "-1/3", copies: n }, dᶜ: { colour: "3bar", Q: "1/3", copies: n }, e: { Q: -1, copies: n }, eᶜ: { Q: 1, copies: n } },
      scalars: {}, start: { at: TODAY.at, inverse: { colour: TODAY.inverse.colour, Q: 127.95 } },
    }),
  },
  unseen: {
    words: "What is the dark matter?",
    about: "Everything that we see is here, and it is less than a fifth of all matter in our universe. The rest is dark. Drag in a particle that could be it: a moon marks one that would do. Nobody knows the right answer.",
    make: (n) => ({ name: "Our universe, looking for dark matter", group: OURS, fermions: matter(n), scalars: HIGGS, start: TODAY }),
  },
  four: {
    words: "Four colours",
    about: "Quarks with four colours, with charges to suit. All looks well but for one thing: with four colours and a lepton pair, a family counts five weak doublets, so an odd number of families is one too few or one too many. Try two or four families.",
    make: (n) => ({ name: "Four colours", group: { ...OURS, colour: "SU(4)" }, fermions: matter(n, 4), scalars: HIGGS, start: TODAY }),
  },
  five: {
    words: "Five colours",
    about: "With five colours the weak doublets come in pairs again, for any number of families. A proton would be made of five quarks.",
    make: (n) => ({ name: "Five colours", group: { ...OURS, colour: "SU(5)" }, fermions: matter(n, 5), scalars: HIGGS, start: TODAY }),
  },
  extra: {
    words: "A fourth force: what is missing?",
    about: "A new force X that feels quarks by 1/3 and leptons by 1, the other way for antimatter. Two scales tip. One more particle would level both, and it feels nothing but X.",
    make: (n) => ({ name: "B − L, unfinished", group: { ...OURS, X: "U(1)" }, fermions: withX(n), scalars: HIGGS, start: { at: TODAY.at, inverse: { ...TODAY.inverse, X: 60 } } }),
  },
  neutrinos: {
    words: "A fourth force, with neutrinos",
    about: "The fourth force again, now with a right-handed neutrino in each family. That is a real idea for why neutrinos have mass, and experiments look for the X boson.",
    make: (n) => ({ name: "B − L", group: { ...OURS, X: "U(1)" }, fermions: { ...withX(n), νᶜ: { X: 1, copies: n } }, scalars: { ...HIGGS, S: { X: 2 } }, start: { at: TODAY.at, inverse: { ...TODAY.inverse, X: 60 } } }),
  },
  mirror: {
    words: "Left and right alike",
    about: "The weak force of our universe feels only left-handed particles. Here a second one feels the right-handed ones, and nature treats both alike until something breaks it.",
    make: (n) => ({
      name: "Left-right symmetric", group: { colour: "SU(3)", L: "SU(2)", R: "SU(2)", BL: "U(1)" },
      fermions: { q: { colour: "3", L: "2", BL: "1/3", copies: n }, qᶜ: { colour: "3bar", R: "2", BL: "-1/3", copies: n }, ℓ: { L: "2", BL: -1, copies: n }, ℓᶜ: { R: "2", BL: 1, copies: n } },
      scalars: { Φ: { L: "2", R: "2" }, Δ: { R: "3", BL: 2 } }, start: { at: 1e10, inverse: split(1e10, 4) },
    }),
  },
  patisalam: {
    words: "Leptons as a fourth colour",
    about: "Pati and Salam's idea of 1974. A quark in three colours and a lepton are one particle in four, so a whole family is just two fields.",
    make: (n) => {
      const { colour, weak, Y } = oursAt(1e14);
      return {
        name: "Pati–Salam", group: { four: "SU(4)", L: "SU(2)", R: "SU(2)" },
        fermions: { ψ: { four: "4", L: "2", copies: n }, ψᶜ: { four: "4bar", R: "2", copies: n } },
        scalars: { Φ: { L: "2", R: "2" }, Δ: { four: "10", R: "3" } }, start: { at: 1e14, inverse: rounded({ four: colour, L: weak, R: Y - (2 / 3) * colour }) },
      };
    },
  },
  georgi: {
    words: "All three forces in one, SU(5)",
    about: "Georgi and Glashow's idea of 1974. One force, and a family is two fields that balance each other: −1 + 1 = 0. A proton could then decay, which nobody has ever seen.",
    make: (n) => ({ name: "SU(5)", group: { one: "SU(5)" }, fermions: { F: { one: "5bar", copies: n }, T: { one: "10", copies: n } }, scalars: { H: { one: "5" }, Σ: { one: "24", real: true } }, start: { at: 1e15, inverse: { one: 42 } } }),
  },
  ten: {
    words: "A family as one particle, SO(10)",
    about: "One force and one field for each family: the 15 states of our matter, and one more that would be a right-handed neutrino. For this symmetry there is no scale that could tip. Everyone writes SO(10), though a 16 strictly needs its double cover, Spin(10).",
    make: (n) => ({ name: "SO(10)", group: { one: "SO(10)" }, fermions: { F: { one: "16", copies: n } }, scalars: { H: { one: "10" } }, start: { at: 1e16, inverse: { one: 40 } } }),
  },
  empty: {
    words: "An empty universe",
    about: "Our three forces and nothing for them to act on. The rest is up to you.",
    make: () => ({ name: "A universe of my own", group: OURS, fermions: {}, scalars: {}, start: TODAY }),
  },
};
export const universe = (which, families = 3) => structuredClone(UNIVERSES[which].make(families));

// --- what a hand can do to it. Each gives a new universe and leaves the old one alone --------------------------------------------
const copy = (u) => structuredClone(u);
const kindOf = (u, id) => (Object.hasOwn(u.fermions, id) ? "fermions" : Object.hasOwn(u.scalars, id) ? "scalars" : null);
const need = (u, id) => kindOf(u, id) ?? (() => { throw new RangeError(`gauge: there is no field ${id}`); })();
export const isU1 = (name) => /^U\(1\)$/u.test(name);
export const abelianOf = (u) => Object.keys(u.group).filter((name) => isU1(u.group[name]));
export const simpleOf = (u) => Object.keys(u.group).filter((name) => !isU1(u.group[name]));
export const FIELDS = 30; // the most that a universe can have here
const LOWER = ["₀", "₁", "₂", "₃", "₄", "₅", "₆", "₇", "₈", "₉"];
function newName(u, scalar) {
  for (let k = 1; ; k++) {
    const name = `${scalar ? "φ" : "ψ"}${[...String(k)].map((d) => LOWER[d]).join("")}`;
    if (!kindOf(u, name)) return name;
  }
}

/** Puts a field in: `spec` as in a theory, and whether it is a scalar. Says what it is called now. */
export function add(u, spec, { scalar = false, id = newName(u, scalar) } = {}) {
  if (Object.keys(u.fermions).length + Object.keys(u.scalars).length >= FIELDS) throw new RangeError(`gauge: ${FIELDS} fields are the most there is room for`);
  const out = copy(u);
  out[scalar ? "scalars" : "fermions"][id] = { ...spec };
  theory(out);
  return { universe: out, id };
}
export function remove(u, id) {
  const out = copy(u);
  delete out[need(u, id)][id];
  if (out.added) out.added.fields = out.added.fields.filter((name) => name !== id);
  return loosened(out);
}
/** Takes the masses away that the symmetry no longer allows, as when one of a pair has changed or gone. */
function loosened(u) {
  for (const mass of new Set(Object.values(u.fermions).map((spec) => spec.mass).filter(Boolean))) {
    const those = Object.entries(u.fermions).filter(([, spec]) => spec.mass === mass);
    try {
      theory({ group: u.group, fermions: Object.fromEntries(those) });
    } catch (e) {
      if (!/ mass/u.test(e.message)) throw e;
      for (const [, spec] of those) delete spec.mass;
    }
  }
  return u;
}
/** Changes what a field is: its representation or charge under a force by the force's name, `copies`, or `mass`. What is given as null goes. */
export function change(u, id, what) {
  const out = copy(u);
  const spec = out[need(u, id)][id];
  for (const [key, value] of Object.entries(what)) if (value === null) delete spec[key]; else spec[key] = value;
  if (!what.mass) loosened(out);
  theory(out);
  return out;
}
/** Adds a fermion's mirror partner: every representation conjugate, every charge the other way. The two could then have a mass together. */
export function mirrored(u, id) {
  const kind = need(u, id);
  if (kind === "scalars") throw new RangeError("gauge: a scalar has its antiparticle already");
  const spec = u.fermions[id];
  const other = Object.fromEntries(Object.entries(spec).filter(([key]) => key !== "copies").map(([key, v]) => {
    if (!Object.hasOwn(u.group, key)) return [key, v];
    if (isU1(u.group[key])) return [key, String(Fraction.of(v).times(-1))];
    return [key, conjugateOf(u.group[key], v)];
  }));
  return add(u, { ...other, copies: spec.copies ?? 1 }).universe;
}
/** What a new force can be. */
export const GROUPS = ["U(1)", "SU(2)", "SU(3)", "SU(4)", "SU(5)", "SU(6)", "SU(7)", "SU(8)", "SO(7)", "SO(8)", "SO(9)", "SO(10)", "SO(11)", "SO(12)", "Sp(4)", "Sp(6)", "Sp(8)", "G2", "F4", "E6", "E7", "E8"];
export const FORCES_MOST = 6;
export function addForce(u, kind) {
  const names = isU1(kind) ? ["Y", "X", "Z", "U", "V", "K"] : ["A", "C", "D", "E", "F", "M"];
  if (Object.keys(u.group).length >= FORCES_MOST) throw new RangeError(`gauge: ${FORCES_MOST} forces are the most there is room for`);
  const name = names.find((n) => !Object.hasOwn(u.group, n));
  const out = copy(u);
  out.group[name] = kind;
  out.start.inverse[name] = 40;
  return { universe: out, name };
}
/** Takes a force away. What carried it is then indifferent to it. */
export function removeForce(u, name) {
  if (Object.keys(u.group).length < 2) throw new RangeError("gauge: a universe here needs a force");
  const out = copy(u);
  delete out.group[name];
  delete out.start.inverse[name];
  if (out.added) out.added.forces = out.added.forces.filter((it) => it !== name);
  for (const spec of [...Object.values(out.fermions), ...Object.values(out.scalars)]) delete spec[name];
  return loosened(out);
}
/** Another group for a force. A field that had the smallest representation, or its mirror image, has the new one's; any other has to be chosen again. */
export function changeForce(u, name, kind) {
  if (isU1(kind) !== isU1(u.group[name])) throw new RangeError("gauge: a U(1) counts charges and the others don't, so take the force away and add another");
  const out = copy(u);
  const old = u.group[name];
  const labels = (which) => `${representation(old, which).labels}`;
  const [plain, turned] = [smallest(old), conjugateOf(old, smallest(old))].map(labels);
  out.group[name] = kind;
  for (const spec of [...Object.values(out.fermions), ...Object.values(out.scalars)]) {
    if (!(name in spec)) continue;
    const was = labels(spec[name]);
    if (was === plain) spec[name] = smallest(kind);
    else if (was === turned) spec[name] = conjugateOf(kind, smallest(kind));
    else delete spec[name];
    if (spec.real) delete spec.real;
  }
  loosened(out);
  theory(out);
  return out;
}
/** The number of families: every fermion there were `from` of now has `to` copies. One with a mass of its own is no part of a family. */
export function families(u, from, to) {
  const out = copy(u);
  for (const spec of Object.values(out.fermions)) if (!spec.mass && !spec.dark && (spec.copies ?? 1) === from) spec.copies = to;
  return out;
}
/** 1/α of a force at the scale where the lines start. */
export function strength(u, name, inverse) {
  const out = copy(u);
  out.start.inverse[name] = Math.min(Math.max(inverse, 0.5), 200);
  return out;
}

/** A universe from the text of a file, checked. */
export function opened(text) {
  let given;
  try {
    given = JSON.parse(text);
  } catch {
    throw new TypeError("gauge: that isn't JSON");
  }
  const t = theory(given);
  if (t.fermions.length + t.scalars.length > FIELDS || Object.keys(given.group).length > FORCES_MOST) throw new RangeError(`gauge: there is room for ${FORCES_MOST} forces and ${FIELDS} fields`);
  // One name for each group from here on, as Spin(10) and SO(10), or SO(6) and SU(4), are the same to this lab.
  for (const [name, kind] of Object.entries(given.group)) given.group[name] = isU1(kind.replace(/\s/gu, "").replace(/^U1$/iu, "U(1)")) ? "U(1)" : group(kind).name;
  // The lab has left-handed matter only, so a right-handed field comes in as its antiparticle, and a hand can pull it as any other.
  const fermions = Object.fromEntries(Object.entries(given.fermions ?? {}).map(([id, { hand = "left", ...spec }]) => [id, hand === "left" ? spec
    : Object.fromEntries(Object.entries(spec).map(([key, v]) => [key, !(key in given.group) ? v : isU1(given.group[key]) ? String(Fraction.of(v).times(-1)) : conjugateOf(given.group[key], v)]))]));
  const inverse = Object.fromEntries(Object.keys(given.group).map((name) => {
    const v = Number(given.start?.inverse?.[name] ?? 40);
    if (!(v > 0 && Number.isFinite(v))) throw new RangeError(`gauge: the strength of ${name} has to be a number above 0`);
    return [name, v];
  }));
  const at = Number(given.start?.at ?? TODAY.at);
  if (!(at >= 1 && at <= 1e19)) throw new RangeError("gauge: the scale of the strengths has to be between 1 and 10¹⁹ GeV");
  const scalars = given.scalars ?? {};
  const known = (list, all) => (Array.isArray(list) ? list.filter((name) => typeof name === "string" && all.some((it) => Object.hasOwn(it, name))) : []);
  const added = { kind: String(given.added?.kind ?? ""), fields: known(given.added?.fields, [fermions, scalars]), forces: known(given.added?.forces, [given.group]) }; // the dark matter that the lab put in
  return { name: String(given.name ?? "").slice(0, 60), group: given.group, fermions, scalars, start: { at, inverse }, ...(added.fields.length + added.forces.length ? { added } : {}) };
}
/** The universe as text, with fractions in lowest terms and strengths to six digits. */
export const file = (u) => JSON.stringify(u, (key, v) => (typeof v === "string" && /^-?\d+\/[1-9]\d*$/u.test(v) ? String(Fraction.of(v)) : typeof v === "number" ? Number(v.toPrecision(6)) : v), 2);

// --- what there is to choose from -----------------------------------------------------------------------------------------------
/** The smallest representation of a group, as a theory has it: its number of states, or its Dynkin labels where that would fit more than one. */
export const smallest = (kind) => choices(kind)[1][0];
/** The mirror image of a representation, written the same way. */
function conjugateOf(kind, which) {
  const { conjugate } = representation(kind, which);
  return choices(kind).find(([, , , labels]) => labels === `${conjugate}`)?.[0] ?? conjugate;
}
const bar = (n) => `${n}bar`;
const CHOICES = new Map();
/** Representations to pick from, the smallest first: as `[what to write, how it is read, states, Dynkin labels]`. Any other can be had from a file. */
export function choices(kind) {
  if (!CHOICES.has(kind)) CHOICES.set(kind, listOf(kind));
  return CHOICES.get(kind);
}
function listOf(kind) {
  const g = group(kind);
  const n = g.rank + 1;
  const unit = (...at) => { const l = Array(g.rank).fill(0); for (const i of at) l[i < 0 ? g.rank + i : i] += 1; return l; };
  const lists = {
    A: g.rank === 1 ? [unit(0), unit(0, 0), unit(0, 0, 0)] : [unit(0), unit(-1), ...(n > 3 ? [unit(1), ...(n > 4 ? [unit(-2)] : [])] : []), unit(0, 0), unit(-1, -1), unit(0, -1)],
    B: [unit(0), unit(-1), unit(1)], C: [unit(0), unit(1), unit(0, 0)], D: [unit(0), unit(-1), unit(-2), unit(1)],
    G: [[1, 0], [0, 1]], F: [[0, 0, 0, 1], [1, 0, 0, 0]], E: g.rank === 6 ? ["27", "27bar", "78"] : g.rank === 7 ? ["56", "133"] : ["248"],
  }[g.type];
  const seen = new Set();
  const out = [["1", "none", 1, `${representation(g, "1").labels}`]];
  for (const l of lists) {
    let r;
    try { r = representation(g, l); } catch { continue; }
    if (seen.has(`${r.labels}`)) continue;
    seen.add(`${r.labels}`);
    const text = numbered(g, r);
    const alike = out.filter(([, t]) => t.replaceAll("′", "") === text).length; // three with 8 states in SO(8), two with 32 in SO(12)
    out.push([named(g, r), text + "′".repeat(alike), r.dim, `${r.labels}`]);
  }
  return out;
}
/** What a representation can be written as: its number where that is enough, and otherwise its labels. */
function named(g, r) {
  for (const name of [`${r.dim}`, bar(r.dim)]) {
    try { if (`${representation(g, name).labels}` === `${r.labels}`) return name; } catch { /* more than one has that number */ }
  }
  return r.labels;
}
const MACRON = "\u0304";
/** How a representation is read: 3, 3̄, 8. */
export function readRep(kind, which) {
  const r = which?.labels ? which : representation(kind, which);
  if (r.dim === 1) return "1";
  return choices(kind).find(([, , , labels]) => labels === `${r.labels}`)?.[1] ?? numbered(group(kind), r);
}
function numbered(g, r) {
  const digits = String(r.dim);
  // Which of a pair has the bar: the one whose number with "bar" is its name, or else the one whose labels lean to the right.
  let barred = false;
  if (`${r.conjugate}` !== `${r.labels}`) {
    try { barred = `${representation(g, bar(r.dim)).labels}` === `${r.labels}`; } catch { barred = `${r.labels}` < `${r.conjugate}`; }
  }
  return barred ? [...digits].map((d) => d + MACRON).join("") : digits;
}

const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
/** What lies in the tray for these forces: the simplest fields, as `{ spec, scalar }`. */
export function tray(u, most = "weak" in u.group && isU1(u.group.Y ?? "") ? 8 : 7) {
  const simple = simpleOf(u);
  const pair = (name) => { const s = smallest(u.group[name]); const m = conjugateOf(u.group[name], s); return same(s, m) ? [s] : [s, m]; };
  const out = [];
  const put = (spec, scalar = false) => { if (!out.some((it) => it.scalar === scalar && same(it.spec, spec))) out.push({ spec, scalar }); };
  if (simple.length > 1) put({ [simple[0]]: pair(simple[0])[0], [simple[1]]: pair(simple[1])[0] });
  for (const name of simple) for (const rep of pair(name)) put({ [name]: rep });
  if (simple.length === 1) { // for one force alone a second kind of field, such as the 10 of SU(5)
    const more = choices(u.group[simple[0]]).slice(1).filter(([w]) => !pair(simple[0]).includes(w));
    for (const [w] of more.slice(0, 2)) put({ [simple[0]]: w });
  }
  if (abelianOf(u).length || !simple.length) put({});
  if (u.group.weak === "SU(2)") put({ weak: "3" }); // the one that could be dark
  const last = simple.at(-1);
  const scalar = last ? { [simple.includes("weak") ? "weak" : last]: pair(simple.includes("weak") ? "weak" : last)[0] } : {};
  return [...out.slice(0, most - 1), { spec: scalar, scalar: true }];
}

const KNOWN = [ // under the three forces of our universe, as left-handed fields
  ["3", "2", "1/6", "left-handed quarks, up and down"], ["3bar", "1", "-2/3", "the antiparticle of a right-handed up quark"], ["3bar", "1", "1/3", "the antiparticle of a right-handed down quark"],
  ["1", "2", "-1/2", "a neutrino and an electron, left-handed"], ["1", "1", "1", "the antiparticle of a right-handed electron"], ["1", "1", "0", "a right-handed neutrino's antiparticle: it feels none of the three"],
];
/** What a field would be in our universe, in words, or null. */
export function known(u, id) {
  if (u.group.colour !== "SU(3)" || u.group.weak !== "SU(2)" || !("Y" in u.group) || simpleOf(u).filter((name) => name !== "dark").length !== 2) return null;
  const kind = kindOf(u, id);
  const spec = u[kind]?.[id];
  if (!spec || spec.mass || String(spec.dark ?? "1") !== "1") return null; // none of ours has a mass of its own or feels a dark force
  const is = (c, w, y) => String(spec.colour ?? "1") === c && String(spec.weak ?? "1") === w && Fraction.of(spec.Y ?? 0).is(y);
  if (kind === "scalars") return is("1", "2", "1/2") || is("1", "2", "-1/2") ? "the Higgs field" : null;
  return KNOWN.find(([c, w, y]) => is(c, w, y))?.[3] ?? null;
}

// --- what follows ---------------------------------------------------------------------------------------------------------------
const POWERS = ["", "", "²", "³"];
const whole = (name) => { const { short } = forceOf(name); return short.includes("−") ? `(${short})` : short; };
const LABEL = {
  cubic: ([a]) => `${whole(a)}³`,
  mixed: ([a, b]) => `${whole(a)}² · ${whole(b)}`,
  charges: (all) => [...new Set(all)].map((f) => `${whole(f)}${POWERS[all.filter((o) => o === f).length]}`).join(" · "),
  gravity: ([a]) => `gravity² · ${whole(a)}`,
  global: ([a]) => `${forceOf(a).short} pairs`,
};
/** What each kind of scale weighs, in a sentence. */
export const WEIGHS = {
  cubic: ([a]) => `Three bosons of the ${forceOf(a).words} at the corners of a triangle of matter. Each field weighs its A: 1 for the smallest kind, −1 for its mirror image, and another number for each larger kind. Every copy counts, and every state under the other forces.`,
  mixed: ([a, b]) => `Two bosons of the ${forceOf(a).words} and one of ${b === "Y" ? "hypercharge" : forceOf(b).short}. Each field weighs its charge ${forceOf(b).short} times its index T for the ${forceOf(a).words}: ½ for a doublet of SU(2) or a triplet of SU(3), and more for larger kinds. Every copy counts, and every state under the other forces.`,
  charges: (all) => `Three bosons that feel charges. Each state weighs ${all.map((f) => forceOf(f).short).join(" × ")}.`,
  gravity: ([a]) => `One boson and two gravitons. Each state weighs its charge ${forceOf(a).short}.`,
  global: ([a]) => `Matter of the smallest kind that feels the ${forceOf(a).words}, for SU(2) a doublet, counts 1, and a larger kind twice its index T. Every copy counts, and every state under the other forces, so a quark doublet in three colours counts 3. The number has to be even. No triangle shows this one: Witten found it in 1982.`,
};

/** Everything that the pictures and the panel say about a universe, as plain data. `gravity` is one of the theories of universe-dark.js, with its number of extra `dimensions`. */
export function judge(u, { top = 19, gravity = "einstein", dimensions = 2 } = {}) {
  const t = theory(u);
  top = Math.max(top, Math.ceil(log10(u.start.at)) + 1); // the strengths where they start are always on the chart
  const conditions = anomalies(t).conditions.filter((c) => gravity !== "none" || c.kind !== "gravity"); // that one is needed only where there are gravitons
  const free = conditions.every((c) => c.ok);
  const b = beta(t, { above: u.start.at }); // where the lines start
  const last = beta(t); // and once every mass is passed
  const heaviest = Math.max(0, ...[...t.fermions, ...t.scalars].filter((f) => f.copies).map((f) => f.mass));
  const alpha = Object.fromEntries(Object.entries(u.start.inverse).map(([name, v]) => [name, 1 / v]));
  const r = run(t, { at: u.start.at, alpha });
  const [simple, abelian] = [t.simple.map((s) => s.name), t.abelian];
  const bosons = Object.fromEntries(t.simple.map((s) => [s.name, s.group.dim]));
  const field = (f, spin) => ({
    id: f.id, scalar: !spin, copies: f.copies, mass: f.mass, dim: f.dim, kind: f.kind, real: f.real, labels: f.parts.map((p) => `${p.labels}`).join("|"), turned: f.parts.map((p) => `${p.conjugate}`).join("|"),
    reps: f.parts.map((p, i) => ({ force: simple[i], dim: p.dim, text: readRep(u.group[simple[i]], p) })).map((p) => ({ ...p, barred: p.text.includes(MACRON) })).filter((p) => p.dim > 1),
    charges: Object.fromEntries(abelian.map((name, i) => [name, { value: Number(f.charges[i]), text: said(f.charges[i], true) }])),
    known: known(u, f.id),
  });
  const forces = [...simple, ...abelian].map((name) => {
    const [own, later] = [b, last].map((v) => (name in v.simple ? v.simple[name] : v.abelian[name][name]));
    const pole = (above) => r.poles.find((p) => p.above === above && p.factor.split(",").includes(name))?.log10 ?? null;
    return {
      name, ...forceOf(name), kind: u.group[name], abelian: abelian.includes(name), bosons: bosons[name] ?? 1,
      inverse: u.start.inverse[name], b: said(own), slope: Number(own), later: String(own) === String(later) ? null : { b: said(later), from: massText(heaviest) }, strong: pole(false), landau: pole(true),
    };
  });
  const grand = simple.length && t.fermions.length ? alike(t) : null;
  const scales = grand ? Object.fromEntries(Object.entries(grand.scales).map(([name, v]) => [name, { value: Number(v), text: String(v) }])) : null;
  const names = forces.map((f) => f.name);
  const meet = names.flatMap((one, i) => names.slice(i + 1).map((two) => {
    if (!scales && (abelian.includes(one) || abelian.includes(two))) return null; // the size of a charge is a matter of taste until something fixes it
    const c = crossing(r, one, two, { scales: Object.fromEntries(Object.entries(scales ?? {}).map(([n, v]) => [n, v.text])), low: u.start.at, high: 10 ** top });
    return c && { one, two, log10: c.log10, inverse: c.inverse };
  })).filter(Boolean);
  const kinks = [...new Set([...t.fermions, ...t.scalars].map((f) => f.mass).filter((m) => m > 0))].map(log10);
  const low = log10(u.start.at) - 4;
  // Past a pole there is no such force. Two U(1)s that leak into each other end together, where neither line has come down to 0.
  const lines = forces.map(({ name, strong, landau }) => {
    const [from, to] = [Math.max(low, strong ?? -Infinity), Math.min(top + 1, landau ?? Infinity)];
    return { name, points: [from, log10(u.start.at), ...kinks.filter((k) => k > from && k < to), to].sort((x, y) => x - y).map((l) => [l, r.inverse(10 ** l)[name]]) };
  });
  const fields = [...t.fermions.map((f) => field(f, true)), ...t.scalars.map((f) => field(f, false))].map((f) => ({ ...f, dark: darkness(f, forces) }));
  const ends = Object.fromEntries(forces.map(({ name, strong, landau }) => [name, [strong ?? -Infinity, landau ?? Infinity]]));
  const others = (l) => { const now = r.inverse(10 ** l); return names.filter((n) => l > ends[n][0] && l < ends[n][1]).map((n) => now[n] * (scales?.[n]?.value ?? 1)); };
  return {
    name: u.name, axion: axion(u, fields), free, forces, scales, meet, lines, fields, gravity: gravityOf(gravity, dimensions, others), at: log10(u.start.at), top, mixed: r.poles.some((p) => p.factor.includes(",") && p.log10 < top),
    states: t.fermions.reduce((s, f) => s + f.dim * f.copies, 0),
    paired: paired(t),
    conditions: conditions.map((c) => {
      const shares = c.shares.map((s) => ({ field: s.field, value: Number(s.value), text: said(s.value, c.kind !== "global") }));
      const side = (sign) => shares.filter((s) => s.value * sign > 0).reduce((s, { value }) => s + abs(value), 0);
      return { id: [c.kind, ...c.factors].join(" "), kind: c.kind, factors: c.factors, label: LABEL[c.kind](c.factors), ok: c.ok, sum: said(c.sum, c.kind !== "global"), value: Number(c.sum), left: side(-1), right: side(1), shares };
    }),
  };
}
/** Whether every fermion has a partner with everything opposite, or is its own. Then all scales are level by themselves, and nothing keeps any of them from being very heavy. */
function paired({ fermions }) {
  const net = new Map();
  for (const f of fermions) {
    const key = (flip) => JSON.stringify([f.parts.map((r) => (flip ? r.conjugate : r.labels)), f.charges.map((q) => String(flip ? q.times(-1) : q))]);
    const [mine, other] = [key(false), key(true)];
    if (mine === other) {
      if (f.kind === "pseudoreal") net.set(mine, ((net.get(mine) ?? 0) + f.copies) % 2);
    } else if (mine < other) net.set(mine, (net.get(mine) ?? 0) + f.copies);
    else net.set(other, (net.get(other) ?? 0) - f.copies);
  }
  return fermions.length > 0 && [...net.values()].every((v) => v === 0);
}

// --- in words -------------------------------------------------------------------------------------------------------------------
const NUMBERS = ["no", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten", "eleven", "twelve"];
export const number = (n) => NUMBERS[n] ?? String(n);
/** Why one scale tips. */
function because({ kind, factors: [a, b], sum, shares }, { fields }) {
  const f = forceOf(a).words;
  const doublets = () => shares.every((s) => fields.find((it) => it.id === s.field).reps.some((r) => r.force === a && r.dim === 2));
  if (kind === "global") return `the ${f} counts ${sum}${doublets() ? " doublets" : ", with its smallest kind of matter as 1"}, and it can only have an even number`;
  if (kind === "cubic") return `for the ${f} matter and its mirror image don't balance: ${sum} is left over`;
  if (kind === "gravity") return `the charges ${forceOf(a).short} of all states add up to ${sum}, and gravity needs 0`;
  if (kind === "mixed") return `the charges ${forceOf(b).short} of all that feels the ${f} leave ${sum}, and need 0`;
  return `the charges, multiplied three at a time, add up to ${sum} and not to 0`;
}
/** The verdict in one line, and why. */
export function verdict(j) {
  const tipped = j.conditions.filter((c) => !c.ok);
  if (!j.fields.some((f) => !f.scalar && f.copies)) return { short: "Nothing here to go wrong", why: "There is no matter yet. Forces alone always hold together." };
  if (!tipped.length) {
    return { short: "This universe holds together", why: !j.conditions.length ? "For these forces there is no scale that could tip."
      : j.paired ? "Every particle has a mirror partner, so each scale is level by itself. But then nothing keeps them light: the symmetry would let all of them be as heavy as you like."
      : `${j.conditions.length === 1 ? "The one scale is" : j.conditions.length === 2 ? "Both scales are" : `All ${number(j.conditions.length)} scales are`} level, and not by mirror partners. So the symmetry also keeps ${j.fields.filter((f) => !f.scalar).length === 1 ? "this particle" : "at least some of these particles"} from having a mass of its own.` };
  }
  const first = tipped.find((c) => c.kind !== "charges") ?? tipped[0];
  const more = tipped.length - 1;
  return { short: "This universe can't exist", why: `${capital(because(first, j))}.${more ? ` ${capital(number(more))} more ${more === 1 ? "scale tips" : "scales tip"} too.` : ""}` };
}
const power = (l) => `10${[...String(Math.round(l))].map((d) => ({ "-": "⁻", 0: "⁰", 1: "¹", 2: "²", 3: "³", 4: "⁴", 5: "⁵", 6: "⁶", 7: "⁷", 8: "⁸", 9: "⁹" })[d]).join("")}`;
export const scaleOf = (l) => (l > -3.5 && l < 3.5 ? `${Number((10 ** l).toPrecision(1))} GeV` : `${power(l)} GeV`);
/** What becomes of a force, from one loop. */
export function fate(f) {
  const { slope, strong, landau } = f;
  if (abs(slope) < 1e-12) return "the same at every energy";
  if (slope < 0) return strong !== null && strong > -4 ? `strong below some ${scaleOf(strong)}` : "stronger at low energies";
  return landau !== null && landau < 60 ? `infinite near ${scaleOf(landau)}` : "stronger at high energies";
}

// --- the Lagrangian -------------------------------------------------------------------------------------------------------------
const barred = (id) => id.replace(/^./u, (ch) => ch + MACRON).normalize("NFC");
/** A charge in front of a coupling. */
const factor = ({ value, text }) => (abs(value) === 1 ? "" : `${text.replace(/^[+−]/u, "")} `);
const flip = { "+": "−", "−": "+" };
/** What D_μ does to a field, piece by piece, each with the force that it comes from. The signs are those of the Standard Model's lab. */
function covariant(field, forces) {
  const parts = forces.map((f) => {
    if (f.abelian) {
      const q = field.charges[f.name];
      return q.value === 0 ? null : [`${q.value > 0 ? f.sign : flip[f.sign]} i ${factor(q)}${f.coupling} ${f.boson}_μ`, f.name];
    }
    const rep = field.reps.find((r) => r.force === f.name);
    return rep && [`${f.sign} i ${f.coupling} ${f.kind === "SU(2)" && rep.dim === 2 ? `½τ^${f.index}` : `T^${f.index}`} ${f.boson}^${f.index}_μ`, f.name];
  }).filter(Boolean);
  return parts.length ? [["(∂_μ", null], ...parts.flatMap((p) => [[" ", null], p]), [")", null]] : [["∂_μ", null]];
}
/** What a field feels, as short as it goes: strong 3, left 2, B−L +1/3. */
const feels = (f, forces) => forces.map((k) => (k.abelian ? f.charges[k.name].value !== 0 && `${k.short} ${f.charges[k.name].text}` : f.reps.filter((r) => r.force === k.name).map((r) => `${k.short} ${r.text}`)[0])).filter(Boolean).join(", ") || "feels nothing";
/**
 * The Lagrangian as lines `{ math, parts, words, field, force }`, where `parts` is the maths in pieces, each with the force that it is due to. In `math`, ^ and _ raise and lower the letter or the {…} behind them. Fermions are all left-handed. Terms between matter and
 * scalars, and the potential of the scalars, are named and not worked out.
 */
export function lagrangian(j) {
  const lines = j.forces.map((f) => ({
    math: f.abelian ? `− ¼ ${f.boson}_{μν} ${f.boson}^{μν}` : `− ¼ ${f.boson}^${f.index}_{μν} ${f.boson}^{${f.index}μν}`, force: f.name,
    words: f.abelian ? `${capital(f.words)}: one boson` : `${capital(f.words)}, ${f.kind}: ${f.bosons} bosons`,
  }));
  for (const f of j.fields) {
    if (!f.copies) continue;
    const derived = covariant(f, j.forces);
    const around = (before, after) => { const parts = [[before, null], ...derived, [after, null]]; return { math: parts.map(([text]) => text).join(""), parts, field: f.id }; };
    const times = f.copies > 1 ? `${f.copies} copies` : "";
    lines.push(f.scalar
      ? { ...(f.real ? around("+ ½ [", ` ${f.id}]²`) : around("+ |", ` ${f.id}|²`)), words: [f.known ? capital(f.known) : `A scalar field, ${feels(f, j.forces)}`, times].filter(Boolean).join(", ") }
      : { ...around(`+ i ${barred(f.id)} γ^μ `, ` ${f.id}`), words: [f.known ? capital(f.known) : capital(feels(f, j.forces)), times].filter(Boolean).join(", ") });
  }
  lines.push(...massive(j.fields.filter((f) => f.copies && f.mass)));
  if (j.axion) lines.push({ math: "+ (a/f_a) (g_s^2/32π^2) G^a_{μν} G̃^{aμν}", latex: "+ \\frac{a}{f_a}\\frac{g_s^2}{32\\pi^2}G^a_{\\mu\\nu}\\tilde G^{a\\mu\\nu}", words: "What is left of Q at low energies: the axion meets the gluons" });
  if (j.fields.some((f) => f.scalar && f.copies)) {
    lines.push({ math: `− V(${j.fields.filter((f) => f.scalar && f.copies).map((f) => f.id).join(", ")})`, words: "How the scalars act on themselves: not worked out here" });
    if (j.fields.some((f) => !f.scalar && f.copies)) lines.push({ math: "− (y ψ ψ φ + h.c.)", words: "How scalars and matter meet: not worked out here" });
  }
  return [...lines, ...j.gravity.terms.map((l) => ({ ...l, gravity: true }))];
}
/** Whether the lab's own axion is here, with the heavy quarks that let it meet the gluons. A scalar that is only called a could be anything. */
const axion = ({ added }, fields) => added?.kind === "axion" && ["Q", "Qᶜ", "a"].every((id) => added.fields.includes(id) && fields.some((f) => f.id === id && f.copies > 0 && f.reps.some((r) => r.force === "colour") === (id !== "a")));
/** The copies of a field, one by one. */
const oneByOne = (f) => (f.copies === 1 ? [f.id] : Array.from({ length: f.copies }, (_, k) => `${/[₀-₉]/u.test(f.id) ? `(${f.id})` : f.id}_${k + 1 > 9 ? `{${k + 1}}` : k + 1}`));
/**
 * A line for each mass that fields have of their own. A mass joins a field to its mirror image. What is its own mirror image is joined to itself, with half of one. Where that holds but for a sign, as for
 * a pair of the weak force, a field's mass with itself is 0, so there it takes two copies or two fields.
 */
function massive(fields) {
  const matter = fields.filter((f) => !f.scalar);
  const done = new Set();
  const say = (those, sum, half = "") => { those.forEach((f) => done.add(f.id)); return [{ math: `− ${half}m (${sum} + h.c.)`, words: `${those.map((f) => f.id).join(", ")} ${those.length > 1 ? "have a mass of their" : "has a mass of its"} own: ${massText(those[0].mass)}` }]; };
  const partners = (f) => matter.filter((o) => o !== f && !done.has(o.id) && o.mass === f.mass && mirrors(f, o));
  const lines = matter.flatMap((f) => { // a field and another with as many copies
    const other = !done.has(f.id) && f.kind !== "real" && partners(f).find((o) => o.copies === f.copies);
    return other ? say([f, other], `${f.id} ${other.id}`) : [];
  });
  for (const f of matter) {
    if (done.has(f.id)) continue;
    if (f.kind === "real") { lines.push(...say([f], `${f.id} ${f.id}`, "½ ")); continue; }
    const others = partners(f);
    const like = [f, ...(f.kind === "complex" && others.length ? partners(others[0]).filter((o) => o !== f) : [])];
    const [left, right] = [like, others].map((all) => all.flatMap(oneByOne));
    const pairs = f.kind === "complex" ? left.map((id, k) => [id, right[k]]) : [...left, ...right].flatMap((id, k, all) => (k % 2 ? [] : [[id, all[k + 1]]]));
    const words = pairs.map((pair) => pair.join(" "));
    lines.push(...say([...like, ...others], (words.length > 3 ? [words[0], words[1], "…", words.at(-1)] : words).join(" + ")));
  }
  return [...lines, ...fields.filter((f) => f.scalar).map((f) => ({ math: f.real ? `− ½ m^2 ${f.id}^2` : `− m^2 |${f.id}|^2`, words: `${f.id} has a mass of its own: ${massText(f.mass)}` }))];
}
const mirrors = (f, o) => f.turned === o.labels && Object.keys(f.charges).every((name) => f.charges[name].value === -o.charges[name].value);
const GREEK = { μ: "\\mu ", ν: "\\nu ", γ: "\\gamma", τ: "\\tau", ψ: "\\psi", φ: "\\phi", Φ: "\\Phi", χ: "\\chi", Δ: "\\Delta", Σ: "\\Sigma", ℓ: "\\ell", "∂": "\\partial", "½": "\\tfrac12 ", "¼": "\\tfrac14 ", "−": "-", "′": "'", ᶜ: "^c", "²": "^2", "…": "\\dots" };
/** The same as LaTeX, to paste. */
export function latex(j) {
  const line = ({ math, latex: own }) => own ?? math.normalize("NFD")
    .replace(new RegExp(`(.)${MACRON}`, "gu"), "\\bar{$1}")
    .replace(/(\d+)\/(\d+)/gu, "\\tfrac{$1}{$2}")
    .replace(/[₀-₉]+/gu, (d) => `_{${[...d].map((ch) => LOWER.indexOf(ch)).join("")}}`)
    .replace("h.c.", "\\text{h.c.}")
    .replace(/[μνγτψφΦχΔΣℓ∂½¼−′ᶜ²…]/gu, (ch) => GREEK[ch]).replace(/\s+/gu, " ").replace(/ \}/gu, "}");
  return `\\begin{aligned}\n\\mathcal{L} ={}& ${lagrangian(j).map(line).join(" \\\\\n& ")}\n\\end{aligned}`;
}
