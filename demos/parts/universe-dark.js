// Dark matter and gravity for demos/universe.js: the ideas there are for each as plain data, what each one adds to a universe, which particles could be dark at all, and how
// strong gravity is against energy. Nothing in here draws, and all energies and masses are in GeV. docs/universe.md has the formulas and the sources of every limit.

import { Fraction } from "../../js/gauge.js";
import { statesOf } from "./universe-colours.js";

const { PI, log10, max, min, sqrt } = Math;

/** Planck's mass √(ħc/G) and the reduced one, √(ħc/8πG), from CODATA's G. */
export const PLANCK = 1.22089e19;
const REDUCED = PLANCK / sqrt(8 * PI);

// --- dark matter ----------------------------------------------------------------------------------------------------------------
const weakly = (u) => (u.group.weak === "SU(2)" && u.group.Y === "U(1)" ? null : "it needs our weak force and hypercharge, and this universe is without one of them");
/** The mass of an axion whose symmetry breaks at the scale f, in GeV: Grilli di Cortona and others, 2016. */
export const axionMass = (f) => (5.7e-15 * 1e12) / f;
export const AXION = 1e12;
/**
 * What dark matter could be: `words` for a list, `about` what it is, `stand` how it stands, `needs(u)` why a universe can't have it, or null, and `make(u)` what comes in,
 * as { fermions, scalars, group, inverse }.
 */
export const DARK = {
  none: { words: "None", about: "", stand: "", needs: () => null, make: () => ({}) },
  triplet: {
    words: "Heavy and weak: a triplet", needs: weakly,
    about: "χ feels the weak force as a triplet. The middle one of its three states has no electric charge, and that one would be dark.",
    stand: "To be all of dark matter it would weigh about 2.9 TeV. Telescopes that look for its gamma rays come close to an answer.",
    make: () => ({ fermions: { χ: { weak: "3", mass: 2860 } } }),
  },
  doublet: {
    words: "Heavy and weak: a pair of doublets", needs: weakly,
    about: "χ and its mirror partner are weak doublets, each with one state without electric charge.",
    stand: "That state feels the Z boson, and detectors would have seen it long ago. Only if something splits it into two of slightly different mass is it still possible, at about 1.1 TeV.",
    make: () => ({ fermions: { χ: { weak: "2", Y: "1/2", mass: 1080 }, χᶜ: { weak: "2", Y: "-1/2", mass: 1080 } } }),
  },
  sterile: {
    words: "A sterile neutrino", needs: () => null,
    about: "N feels no force but gravity, so no scale and no line knows of it. It could mix a little with neutrinos.",
    stand: "It would now and then decay into X-rays. Telescopes have looked and leave little room, if it is all of dark matter and as simple as this.",
    make: () => ({ fermions: { N: { mass: 1e-5 } } }),
  },
  axion: {
    words: "An axion",
    about: "a is a wave more than a particle, billions of times lighter than an electron. It comes with a symmetry that tips the scale of the strong force on purpose, which is allowed as no force rests on it. Here a very heavy quark Q does that.",
    stand: "Experiments with magnets and microwaves have searched a small part of the masses it could have.",
    needs: (u) => (/^SU\((?!2\))/u.test(u.group.colour ?? "") ? null : "it needs our strong force, and this universe has none of its own"),
    make: (u) => {
      const charge = Object.hasOwn(u.group, "Y") ? u.fermions.dᶜ?.Y ?? 0 : 0; // as our down quark has it, so that Q can decay
      const three = u.group.colour.match(/\d+/u)[0];
      const Y = (sign) => (Fraction.of(charge).zero ? {} : { Y: String(Fraction.of(charge).times(sign)) });
      return { fermions: { Q: { colour: three, ...Y(-1), mass: AXION }, Qᶜ: { colour: `${three}bar`, ...Y(1), mass: AXION } }, scalars: { a: { real: true, mass: axionMass(AXION) } } };
    },
  },
  portal: {
    words: "A scalar that only the Higgs field knows",
    about: "S feels none of the forces. The one thing that it can do is meet the Higgs field.",
    stand: "Detectors deep underground leave it little more than a narrow range near 62 GeV, half the mass of the Higgs boson.",
    needs: () => null,
    make: () => ({ scalars: { S: { real: true, mass: 62 } } }),
  },
  hidden: {
    words: "A dark force of its own",
    about: "χ feels nothing but a strong force that our matter doesn't feel. It could make dark protons, about as heavy as ours.",
    stand: "Clusters of galaxies that went through each other show that dark matter hardly touches itself: less than half a cm² for each gram. That limits such a force and rules out none.",
    needs: (u) => (Object.hasOwn(u.group, "dark") ? "this universe has a dark force already" : Object.keys(u.group).length < 6 ? null : "there is no room for another force"),
    make: () => ({ group: { dark: "SU(3)" }, inverse: { dark: 7 }, fermions: { χ: { dark: "3" }, χᶜ: { dark: "3bar" } } }),
  },
};
const each = (it) => ["fermions", "scalars"].flatMap((kind) => Object.entries(it[kind] ?? {}).map(([id, spec]) => [kind, id, spec]));
/**
 * A universe with a kind of dark matter put in, as { universe, missing }: `missing` says why there is none. What came in is noted in the universe as `added`, so that it can go again and nothing else does.
 */
export function withDark(u, which) {
  const more = DARK[which].needs(u) ? null : DARK[which].make(u);
  const taken = more && each(more).find(([, id]) => u.fermions[id] || u.scalars[id]);
  const missing = more ? (taken ? `this universe has another ${taken[1]} already` : null) : DARK[which].needs(u);
  if (missing) return { universe: u, missing };
  const out = structuredClone(u);
  Object.assign(out.group, more.group);
  Object.assign(out.start.inverse, more.inverse);
  for (const [kind, id, spec] of each(more)) out[kind][id] = spec;
  if (which !== "none") out.added = { kind: which, fields: each(more).map(([, id]) => id), forces: Object.keys(more.group ?? {}) };
  return { universe: out, missing: null };
}
/** The universe without what `withDark` put in. */
export function withoutDark(u) {
  if (!u.added) return u;
  const { added, ...out } = structuredClone(u);
  for (const id of added.fields) { delete out.fermions[id]; delete out.scalars[id]; }
  for (const name of added.forces) {
    if (Object.keys(out.group).length < 2) continue;
    delete out.group[name];
    delete out.start.inverse[name];
    for (const spec of [...Object.values(out.fermions), ...Object.values(out.scalars)]) delete spec[name];
  }
  return out;
}

const OURS = ["colour", "weak", "Y", "Q"];
const LARGER = ["four", "one", "L", "R", "BL"]; // forces that ours are a part of
const feltBy = (f) => [...f.reps.map((r) => r.force), ...Object.keys(f.charges).filter((name) => f.charges[name].value !== 0)];
/**
 * Whether a field of `judge` could be dark matter: { grade, why }, with the grade "could", "hardly" or "no", or null where nobody can say from the list alone. It takes for granted that forces break
 * as ours do. Dark is what has no electric charge and doesn't feel the strong force. Whether it lasts, and how much of it there would be, is another question.
 */
export function darkness(field, forces) {
  const nothing = { reps: [], charges: Object.fromEntries(forces.filter((f) => f.abelian).map((f) => [f.name, { value: 0, text: "0" }])) };
  if (statesOf(nothing, forces)[0].Q === null) return null; // no electric charge here, so no light as we know it
  const felt = feltBy(field);
  const seen = felt.filter((name) => OURS.includes(name) || LARGER.includes(name));
  if (!seen.length) return { grade: "could", why: felt.length ? "it feels none of our forces" : "it feels nothing but gravity" };
  const states = statesOf(field, forces);
  if (states.some((s) => s.colour === null || s.Q === null)) return null;
  const quiet = states.filter((s) => s.colour === 0 && s.step === 0).length; // a step of 0 is a charge of exactly 0
  if (!quiet) {
    if (states.some((s) => s.colour === 0 && Math.abs(s.Q) < 0.001)) return { grade: "hardly", why: "its electric charge is tiny but not zero, so it would shine a little" };
    if (states.every((s) => s.colour !== 0)) return { grade: "no", why: "it feels the strong force, so it would stick to the nuclei of atoms" };
    return { grade: "no", why: states.length > 1 ? "each of its states has an electric charge or a colour, so light would show it" : "it has an electric charge, so light would show it" };
  }
  if (seen.some((name) => LARGER.includes(name)) || felt.length > seen.length) return null;
  if (field.known) return { grade: "no", why: field.scalar ? "it fills all of space" : "neutrinos are dark, but far too light and fast to hold a galaxy together" };
  if (field.charges.Y?.value) return { grade: "hardly", why: "it has a state without electric charge, but that one feels the Z boson, and detectors would have seen it, unless something splits it in two" };
  return { grade: "could", why: `${states.length > 1 ? "one of its states has" : "it has"} no electric charge, and it feels only the weak force` };
}

// --- gravity --------------------------------------------------------------------------------------------------------------------
/** The least that the scale of gravity in 4 + n dimensions can be, in GeV: ATLAS, 2021, at 95%. */
export const LARGE = Object.freeze({ 2: 11200, 3: 8500, 4: 7100, 5: 6400, 6: 5900 });
/** The most that a graviton can weigh, in GeV: LIGO, Virgo and KAGRA, 2026, at 90%. */
export const GRAVITON = 1.92e-32;
/** The least ω of Brans and Dicke's theory: Voisin and others, 2020, at 95%. */
export const BRANS = 140000;
/** Up to where a theory of a massive graviton can hold, (m²M)^⅓ with the reduced Planck mass. */
export const massiveEnd = (m = GRAVITON) => (m * m * REDUCED) ** (1 / 3);
/** Milgrom's acceleration, in m/s². */
export const MILGROM = 1.2e-10;
const sixteen = { math: "− (1/16πG_N) R", latex: "-\\frac{1}{16\\pi G_N}R" };
const meets = { math: "− √(8πG_N) h_{μν} T^{μν}", latex: "-\\sqrt{8\\pi G_N}\\,h_{\\mu\\nu}T^{\\mu\\nu}", words: "A graviton h meets everything that has energy, T" };
/**
 * What gravity could be: `words` for a list, `about` and `stand` as above, `states` how many a graviton has, with what comes along, `lines(n)` its part of the Lagrangian, `chart` whether it has a line
 * among the forces, and `why` not. All that have one are quantum theories of gravitons at low energies, and none of them is known to hold at Planck's mass.
 */
export const GRAVITY = {
  einstein: {
    words: "Einstein's", states: 2, chart: true,
    about: "Gravity is the bending of spacetime, carried by gravitons without mass and with two states.",
    stand: "It has passed every test so far. As a quantum theory it works at low energies, and nobody has ever seen a single graviton.",
    lines: () => [{ ...sixteen, words: "Einstein's gravity: R is how much spacetime is bent" }, meets],
  },
  none: { words: "None", states: 0, chart: false, about: "Without gravity the scale with two gravitons isn't needed, so there is one condition less for each charge.", stand: "Nothing would fall, and there would be no stars.", why: "", lines: () => [] },
  massive: {
    words: "A graviton with a mass", states: 5, chart: false,
    about: "A graviton with a mass has five states instead of two, and gravity fades at very long distances.",
    stand: "Gravitational waves show that it is less than 2 × 10⁻²³ eV.",
    why: "With so light a graviton the theory stops being right at 10⁻¹⁵ GeV, far to the left of this chart, so there is no line to draw",
    lines: () => [{ ...sixteen, words: "Einstein's gravity: R is how much spacetime is bent" }, { math: "− ½ m_g^2 (h_{μν} h^{μν} − h^2)", latex: "-\\tfrac12 m_g^2\\left(h_{\\mu\\nu}h^{\\mu\\nu} - h^2\\right)", words: "The graviton's mass, by Fierz and Pauli" }, meets],
  },
  scalar: {
    words: "With a scalar field besides", states: 3, chart: true,
    about: "Brans and Dicke's idea of 1961: the strength of gravity is itself a field, σ, that matter changes a little.",
    stand: "A pulsar with two white dwarfs shows that σ does next to nothing: ω is more than 140 000, and Einstein's gravity is what is left when it is infinite.",
    lines: () => [{ math: "− (1/16π) (σ R − (ω/σ) ∂_μσ ∂^μσ)", latex: "-\\frac{1}{16\\pi}\\left(\\sigma R - \\frac{\\omega}{\\sigma}\\,\\partial_\\mu\\sigma\\,\\partial^\\mu\\sigma\\right)", words: "Brans and Dicke's gravity: σ stands where 1/G stood" }, meets],
  },
  extra: {
    words: "In more dimensions than four", states: 2, chart: true,
    about: "Gravity spreads into small extra dimensions and the other forces don't. So it looks weak from afar, and close up it gets strong much sooner.",
    stand: "The LHC has seen no sign of them, so the scale is at least some 6 to 11 TeV. The line is drawn for that least value.",
    lines: (n) => [
      { math: `− ½ (2π)^{−${n}} M_D^{${2 + n}} R`, latex: `-\\tfrac12(2\\pi)^{-${n}}M_D^{${2 + n}}R`, words: `Einstein's gravity in ${4 + n} dimensions` },
      { math: "− √(8πG_N) Σ_k h^k_{μν} T^{μν}", latex: "-\\sqrt{8\\pi G_N}\\,\\sum_k h^k_{\\mu\\nu}T^{\\mu\\nu}", words: "The graviton and its many heavier copies k" },
    ],
  },
  mond: {
    words: "MOND, instead of dark matter", states: 0, chart: false,
    about: "Milgrom's idea of 1983: there is no dark matter, and gravity falls off more slowly where it is very weak.",
    stand: "It fits how galaxies turn remarkably well. It leaves matter missing in clusters of galaxies, and it has no quantum theory.",
    why: "MOND is a rule for slow and weak gravity, not a quantum theory, so it says nothing about gravitons or these energies",
    lines: () => [{ math: "− (a_0^2/8πG_N) F(|∇Φ|²/a_0^2) − ρΦ", latex: "-\\frac{a_0^2}{8\\pi G_N}F\\!\\left(\\frac{|\\nabla\\Phi|^2}{a_0^2}\\right) - \\rho\\Phi", words: "MOND by Bekenstein and Milgrom, 1984: no quantum theory" }],
  },
};
/** The volume of a ball of radius 1 in n dimensions. */
const ball = (n) => (n < 2 ? [1, 2][n] : (ball(n - 2) * 2 * PI) / n);
/** The size of n extra dimensions, each a circle of this radius, in 1/GeV: M² = Rⁿ M_Dⁿ⁺² with the reduced Planck mass M. */
export const sizeOf = (n, scale = LARGE[n]) => (REDUCED ** 2 / scale ** (n + 2)) ** (1 / n);
/**
 * 1/α of gravity at the energy 10^l GeV, for two particles that each have that energy: α = G E². With extra dimensions every copy of the graviton up to that energy counts, and
 * there are 1 + V (ER)ⁿ of them, with V the volume of a ball. A scalar field pulls at things at rest, so the measured G holds its share, and not at what is nearly as fast as light: there gravity is
 * weaker by that share. null where the theory has nothing to say.
 */
export function weakness(which, l, n = 2) {
  if (!GRAVITY[which].chart) return null;
  const once = 10 ** (2 * (log10(PLANCK) - l));
  if (which === "scalar") return once * (1 + 1 / (2 * BRANS + 3));
  return which === "extra" ? once / (1 + ball(n) * (10 ** l * sizeOf(n)) ** n) : once;
}
/** Where 1/α of gravity is `v`, as a power of ten in GeV. */
export function reaches(which, v, n = 2) {
  let [a, b] = [-20, 20];
  for (let k = 0; k < 60; k++) { const c = (a + b) / 2; if (weakness(which, c, n) > v) a = c; else b = c; }
  return (a + b) / 2;
}
/** What the pictures need of gravity: its line from where it comes into the chart to where it is as strong as can be, and what goes with it. `others` gives 1/α of the other forces at 10^l. */
export function gravityOf(which, n, others = () => []) {
  const { words, states, chart, why = "", lines } = GRAVITY[which];
  const it = { which, n, words, states, why, terms: lines(n), points: null, end: null, level: null };
  if (!chart) return it;
  const [from, end] = [reaches(which, 400, n), reaches(which, 1, n)];
  const points = Array.from({ length: 41 }, (_, k) => from + ((end - from) * k) / 40).map((l) => [l, weakness(which, l, n)]);
  // The first place where it is as strong as one of the others.
  const over = (l) => { const all = others(l).filter((v) => v > 0); return all.length ? weakness(which, l, n) - max(...all) : 1; };
  let level = null;
  if (over(from) > 0 && over(end) < 0) {
    let [a, b] = [from, end];
    for (let k = 0; k < 50; k++) { const c = (a + b) / 2; if (over(c) > 0) a = c; else b = c; }
    level = min(max(a, from), end);
  }
  return { ...it, points, end, level };
}
/** A mass as it is read. */
export function massText(m) {
  const units = [[1e3, "TeV"], [1, "GeV"], [1e-3, "MeV"], [1e-6, "keV"], [1e-9, "eV"], [1e-12, "meV"], [1e-15, "µeV"]];
  if (m >= 1e6 || m < 1e-16) return `${Number((10 ** (log10(m) - Math.floor(log10(m)))).toPrecision(2))} × 10${[...String(Math.floor(log10(m)))].map((d) => "⁻⁰¹²³⁴⁵⁶⁷⁸⁹"["-0123456789".indexOf(d)]).join("")} GeV`;
  const [unit, name] = units.find(([v]) => m >= v * 0.9995) ?? units.at(-1);
  return `${Number((m / unit).toPrecision(3))} ${name}`;
}
