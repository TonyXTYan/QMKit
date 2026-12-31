// Atoms that have been cooled to degeneracy, and what is published about how they push or pull each other when cold. Masses are those of whole atoms, from the
// evaluation of 2020 (Wang and others, Chinese Physics C 45, 030003, 2021), for ytterbium from NIST's table. docs/fermi-sea.md has the sources in full.

const UNIT = 1.66053906892e-27; // kg, CODATA 2022
export const BOHR = 5.29177210544e-11; // m

const atom = (name, symbol, mass, fermion) => Object.freeze({ name, symbol, mass: mass * UNIT, fermion });
/** An atom is a fermion if it has an odd number of neutrons, because it always has as many electrons as protons. */
export const atoms = Object.freeze({
  he3: atom("helium-3", "³He*", 3.01602932197, true),
  he4: atom("helium-4", "⁴He*", 4.00260325413, false),
  li6: atom("lithium-6", "⁶Li", 6.0151228874, true),
  li7: atom("lithium-7", "⁷Li", 7.016003434, false),
  na23: atom("sodium-23", "²³Na", 22.989769282, false),
  k40: atom("potassium-40", "⁴⁰K", 39.96399817, true),
  k41: atom("potassium-41", "⁴¹K", 40.961825256, false),
  rb87: atom("rubidium-87", "⁸⁷Rb", 86.909180529, false),
  sr84: atom("strontium-84", "⁸⁴Sr", 83.9134191, false),
  sr87: atom("strontium-87", "⁸⁷Sr", 86.908877495, true),
  yb173: atom("ytterbium-173", "¹⁷³Yb", 172.9382151, true),
  yb174: atom("ytterbium-174", "¹⁷⁴Yb", 173.9388664, false),
});

const nm = (v) => (1e-9 * v) / BOHR;
/**
 * Two kinds of atom in one trap: fermions of one spin state, and beside them bosons, or the same fermions in another spin state. Scattering lengths are in Bohr
 * radii: `between` the two kinds, with what is not known of it as `error`, and `own` for two of the bosons. `states` says which spin states they are for, and
 * `field` in which magnetic field. Where a field tunes it, `tuned` has the resonance: between(B) = far·(1 − width/(B − at)), in gauss.
 */
export const pairs = Object.freeze({
  "he3-he4": {
    first: "he3", second: "he4", between: nm(29), error: nm(3), own: nm(7.512),
    states: "metastable atoms, spins stretched along the field: $F = 3/2$, $m = 3/2$ with $J = 1$, $m = 1$", field: "any field",
    from: "Measured by Kannan and others (arXiv:2408.04279, 2024); helium-4 by Moal and others (Physical Review Letters 96, 023203, 2006)",
  },
  "li6-li7": {
    first: "li6", second: "li7", between: 40.8, own: 70,
    states: "lithium-6 in either of its two lowest states, lithium-7 in its second lowest", field: "832 G",
    from: "Ferrier-Barbut and others (Science 345, 1035, 2014)",
  },
  "li6-na23": {
    first: "li6", second: "na23", between: -76, error: 5, own: 64.3,
    states: "spins stretched along the field, so that a pair is a triplet", field: "any field",
    from: "Schuster and others (Physical Review A 85, 042721, 2012); sodium by Knoop and others (Physical Review A 83, 042704, 2011)",
  },
  "li6-k41": {
    first: "li6", second: "k41", between: 60.9, own: 60.9,
    states: "both in their lowest state", field: "near 335 G, far from the resonance", tuned: { at: 335.057, width: 0.949, far: 60.9 },
    from: "Lous and others (Physical Review Letters 120, 243403, 2018), who saw the two separate",
  },
  "k40-rb87": {
    first: "k40", second: "rb87", between: -215, error: 10, own: 98.98,
    states: "spins stretched along the field, so that a pair is a triplet", field: "any field",
    from: "Ferlaino and others (Physical Review A 73, 040702, 2006); rubidium by van Kempen and others (Physical Review Letters 88, 093201, 2002)",
  },
  "sr87-sr84": {
    first: "sr87", second: "sr84", between: -57.61, error: 0.61, own: 122.762,
    states: "the ground state, whichever way the nucleus of strontium-87 points", field: "any field",
    from: "Stein, Knöckel and Tiemann (European Physical Journal D 57, 171, 2010)",
  },
  "yb173-yb174": {
    first: "yb173", second: "yb174", between: nm(7.34), error: nm(0.08), own: nm(5.55),
    states: "the ground state, whichever way the nucleus of ytterbium-173 points", field: "any field",
    from: "Kitagawa and others (Physical Review A 77, 012719, 2008)",
  },
  "li6-li6": {
    first: "li6", second: "li6", between: -290,
    states: "its two lowest states", field: "330 G",
    from: "As used by Gross, Gan and Dieckmann (Physical Review A 93, 053424, 2016)",
  },
  "k40-k40": {
    first: "k40", second: "k40", between: 174, tuned: { at: 202.1, width: 7.8, far: 174 },
    states: "$F = 9/2$ with $m = -9/2$ and −7/2", field: "far from the resonance at 202 G",
    from: "Regal, Greiner and Jin (Physical Review Letters 92, 083201, 2004)",
  },
  "yb173-yb173": {
    first: "yb173", second: "yb173", between: nm(10.55), error: nm(0.11),
    states: "any two of the six directions of its nucleus", field: "any field",
    from: "Kitagawa and others (Physical Review A 77, 012719, 2008)",
  },
});

/** The magnetic field, in gauss, at which a resonance gives this scattering length, or null where none does. */
export const fieldFor = ({ at, width, far }, a) => (a === far ? null : at + width / (1 - a / far));
/** And the scattering length in a field. */
export const lengthIn = ({ at, width, far }, field) => far * (1 - width / (field - at));
