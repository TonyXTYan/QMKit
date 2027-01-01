// What the numbers of a lab that counts in units of its own stand for once somebody says what it is about, such as which particle and what a length of 1 is: `units` for such a lab, which
// kit/units.js explains. All factors come from the library's own units.convert.

import { qm } from "../kit/qm.js";

const { convert, scaled, ATOMIC, SI, relativistic } = qm.units;
const [ELECTRON, ATOMIC_MASS] = ["m_e", "u"].map((unit) => convert(1, "mass", unit, "kg"));
const HBAR = convert(1, "action", "hbar", "J s");
const [HELIUM, CALCIUM, RUBIDIUM, STRONTIUM, CAESIUM] = [4.002602, 39.962591, 86.90918, 87.905612, 132.905452].map((mass) => mass * ATOMIC_MASS);

/** What stands behind an energy that is read as a temperature or a frequency, and behind an angle in a time that is read as turns. */
const [TIMES_KB, TIMES_H, TIMES_TURN] = ["k_\\mathrm{B}", "h", "2\\pi"].map((it) => ` $\\times\\,${it}$`);
/** Makes `{ by, unit }` for the quantities of a lab whose units `own` are. */
const from = (own) => (quantity, unit, name = unit, more = {}) => ({ by: convert(1, quantity, own, unit), unit: name, prefixes: true, ...more });
/** An energy as the fields write it. */
const energies = (to) => ({ eV: to("energy", "eV"), K: to("temperature", "K", "K", { after: TIMES_KB }), Hz: to("energy", "Hz h", "Hz", { after: TIMES_H }) });
const inSI = (to) => ({ length: to("length", "m"), time: to("time", "s"), energy: to("energy", "J"), force: to("force", "N"), velocity: to("velocity", "m/s") });

/** A particle of mass `m` in kg, with `length` in metres as 1. Energies are "eV", or "K" for atoms, whose energies are read as temperatures. */
export function particle(id, says, usual, { m, length, energy = "eV" }) {
  const to = from(scaled({ m, length }));
  const si = inSI(to);
  const its = energies(to)[energy];
  const [unit, per] = energy === "K" ? ["K/µm", "um"] : ["eV/nm", "nm"];
  const atomic = (quantity, name) => to(quantity, ATOMIC, name, { prefixes: false });
  return {
    id, words: { says, usual },
    in: {
      usual: { ...si, energy: its, force: { ...its, by: its.by / convert(length, "length", "m", per), unit } },
      si,
      atomic: {
        length: atomic("length", "$a_0$"), time: atomic("time", "$\\hbar/E_\\mathrm{h}$"), energy: atomic("energy", "$E_\\mathrm{h}$"),
        force: atomic("force", "$E_\\mathrm{h}/a_0$"), velocity: atomic("velocity", "$a_0 E_\\mathrm{h}/\\hbar$"),
      },
    },
  };
}
const own = { id: "natural", words: "Natural", says: "$\\hbar$ and the particle's mass are 1, so these numbers hold for any particle." };
const electron = (id, says, length) => particle(id, says, "$\\text{nm}$, $\\text{eV}$", { m: ELECTRON, length });

/** For any particle. */
export const ANY = {
  id: "any", own, label: "A length of 1 is",
  scales: [
    electron("electron", "1 nm, for an electron", 1e-9),
    particle("helium", "1 µm, for a helium-4 atom", "$\\text{µm}$, $\\text{µK}$", { m: HELIUM, length: 1e-6, energy: "K" }),
    particle("rubidium", "1 µm, for a rubidium-87 atom", "$\\text{µm}$, $\\text{nK}$", { m: RUBIDIUM, length: 1e-6, energy: "K" }),
  ],
};
/** For a lab that only an electron makes sense in. */
export const ELECTRONS = { id: "electrons", own: { ...own, says: "$\\hbar$ and the electron's mass are 1." }, label: "A length of 1 is", scales: [electron("electron", "1 nm", 1e-9), electron("electron-10", "10 nm", 1e-8)] };

/** Adds quantities that are so many times another: `{ turn: ["time", 2π] }`. */
const times = (scale, more) => ({
  ...scale, in: Object.fromEntries(Object.entries(scale.in).map(([system, has]) => [system, { ...has, ...Object.fromEntries(Object.entries(more).map(([name, [of, by]]) => [name, { ...has[of], by: by * has[of].by }])) }])),
});
/** A box as wide as a length of 1, with its revival period and a push of one step in momentum, πħ/L, as the speed that goes with it. */
const box = (scale) => times(scale, { revival: ["time", 4 / Math.PI], push: ["velocity", Math.PI] });
export const BOX = {
  id: "box", own: { ...own, says: "Lengths are shares of the box's width $L$ and times are shares of the revival period $T$, so these numbers hold for any particle in any box." }, label: "The box is",
  scales: [
    box(electron("electron", "10 nm wide, for an electron", 1e-8)),
    box(particle("rubidium", "10 µm wide, for a rubidium-87 atom", "$\\text{µm}$, $\\text{nK}$", { m: RUBIDIUM, length: 1e-5, energy: "K" })),
  ],
};

/** Units in which ħ, an energy in joules and a length in metres are 1. The length says nothing where a lab counts in sites. */
const counted = (energy, length = 1) => from(scaled({ m: (HBAR / length) ** 2 / energy, length }));

/** An atom of mass `m` in a lattice whose wells are `d` metres apart, with its recoil energy as 1. A force is read against the atom's weight, since it may well hang in there. */
function lattice(id, says, { m, d }) {
  const to = counted(((Math.PI * HBAR) / d) ** 2 / (2 * m), d);
  const si = inSI(to);
  return { id, words: { says, usual: "$\\text{µm}$, $\\text{kHz}$" }, in: { usual: { ...si, energy: energies(to).Hz, force: { by: si.force.by / (m * 9.80665), unit: "times its weight" } }, si } };
}
export const LATTICE = {
  id: "lattice", label: "The lattice holds",
  own: { id: "natural", words: "Natural", says: "The period $d$ of the lattice and the recoil energy $E_R$ are 1, so these numbers hold for any atom." },
  scales: [
    lattice("strontium", "strontium-88, its wells 266 nm apart", { m: STRONTIUM, d: 266e-9 }),
    lattice("caesium", "caesium-133, its wells 426 nm apart", { m: CAESIUM, d: 426e-9 }),
  ],
};

/** What hops from site to site, by how much energy goes with that, in joules. */
function hopping(id, says, usual, energy, its) {
  const to = counted(energy);
  const by = energy / HBAR;
  const si = { time: to("time", "s"), energy: to("energy", "J"), rate: { by, unit: "per second" }, speed: { by, unit: "sites per second" } };
  return { id, words: { says, usual }, in: { usual: { ...si, energy: energies(to)[its] }, si } };
}
export const HOPPING = {
  id: "hopping", label: "The hopping $J$ is",
  own: { id: "natural", words: "Natural", says: "The hopping $J$ and $\\hbar$ are 1, so these numbers hold for anything that hops." },
  scales: [
    hopping("atoms", "$h$ × 100 Hz, as for cold atoms", "$\\text{Hz}$", convert(100, "energy", "Hz h", "J"), "Hz"),
    hopping("qubits", "$h$ × 10 MHz, as between qubits on a chip", "$\\text{MHz}$", convert(10, "energy", "MHz h", "J"), "Hz"),
    hopping("electrons", "1 eV, as for electrons in a crystal", "$\\text{eV}$", convert(1, "energy", "eV", "J"), "eV"),
  ],
};

/** Something of mass `m` that goes to and fro in a trap `f` times a second. A turn is one such round. */
function trap(id, says, usual, { m, f }) {
  const to = counted(convert(f, "energy", "Hz h", "J"), Math.sqrt(HBAR / (m * 2 * Math.PI * f)));
  const si = inSI(to);
  return times({ id, words: { says, usual }, in: { usual: { ...si, energy: energies(to).K }, si } }, { turn: ["time", 2 * Math.PI] });
}
const RUBIDIUM_TRAP = trap("rubidium", "a rubidium-87 atom, 100 turns a second", "$\\text{µm}$, $\\text{nK}$", { m: RUBIDIUM, f: 100 });
export const TRAP = {
  id: "trap", label: "The trap holds",
  own: { id: "natural", words: "Natural", says: "The size $x_0$ of the ground state and the quantum $\\hbar\\omega$ are 1, so these numbers hold for anything in such a trap." },
  scales: [RUBIDIUM_TRAP, trap("calcium", "a calcium-40 ion, a million turns a second", "$\\text{nm}$, $\\text{µK}$", { m: CALCIUM, f: 1e6 })],
};
/** The same for a cloud of atoms. */
export const CLOUD = { ...TRAP, id: "cloud", scales: [RUBIDIUM_TRAP, trap("helium", "a helium-4 atom, 500 turns a second", "$\\text{µm}$, $\\text{nK}$", { m: HELIUM, f: 500 })] };

/** An atom and light that pass a quantum to and fro, by g/2π in hertz. A loss is a rate too, but far slower than the others, so it has a prefix of its own. */
function coupling(id, says, usual, f) {
  const time = counted(convert(f, "energy", "Hz h", "J"))("time", "s");
  const rate = { by: f, unit: "Hz", prefixes: true, after: TIMES_TURN };
  const inSeconds = { by: 2 * Math.PI * f, unit: "per second" };
  return { id, words: { says, usual }, in: { usual: { time, rate, loss: rate }, si: { time, rate: inSeconds, loss: inSeconds } } };
}
export const COUPLING = {
  id: "coupling", label: "The coupling $g$ is",
  own: { id: "natural", words: "Natural", says: "The coupling $g$ is 1, so these numbers hold for any atom in any box." },
  scales: [
    coupling("rydberg", "$2\\pi$ × 25 kHz, for a Rydberg atom", "$\\text{kHz}$", 25e3),
    coupling("optical", "$2\\pi$ × 10 MHz, for an atom and mirrors", "$\\text{MHz}$", 1e7),
    coupling("circuit", "$2\\pi$ × 100 MHz, for a qubit on a chip", "$\\text{MHz}$", 1e8),
  ],
};

/** For pulses of light between a few levels, which count in a time τ that they are free to choose. */
export const PULSES = {
  id: "pulses", label: "The time $\\tau$ is",
  own: { id: "natural", words: "Natural", says: "The time $\\tau$ is 1 and a coupling counts in $1/\\tau$, so these numbers hold for pulses of any length." },
  scales: [
    coupling("atoms", "10 ns, as for atoms in laser light", "$\\text{MHz}$", 1 / (2 * Math.PI * 1e-8)),
    coupling("circuit", "1 ns, as for a circuit on a chip", "$\\text{MHz}$", 1 / (2 * Math.PI * 1e-9)),
  ],
};

const YS = 1e-24; // s
/** For fields and particles, whose labs count in MeV and fm, and a time in yoctoseconds. A density is an energy on an area. */
const nuclear = () => {
  const [mev, gev] = ["MeV", "GeV"].map(relativistic);
  const metres = convert(1, "length", "fm", "m");
  const inverse = { by: convert(1, "length", "fm", gev), unit: "$\\text{GeV}^{-1}$" }; // a time in fm/c is as many of these as a length in fm
  const MeV = { by: 1, unit: "MeV" };
  const of = (quantity, unit, prefixes = false) => ({ by: convert(1, quantity, mev, unit), unit, prefixes });
  return {
    natural: { length: inverse, time: { ...inverse, by: (inverse.by * YS * SI.c) / metres }, mass: MeV, momentum: MeV, energy: MeV, density: { by: inverse.by ** -2 / 1000, unit: "$\\text{GeV}^3$" } },
    si: { length: { by: metres, unit: "m", prefixes: true }, time: { by: YS, unit: "s", prefixes: true }, mass: of("mass", "kg"), momentum: of("momentum", "kg m/s"), energy: of("energy", "J", true), density: { by: of("energy", "J").by / metres ** 2, unit: "J/m²" } },
  };
};
export const NUCLEAR = {
  id: "nuclear", own: { id: "usual", words: "$\\text{MeV}$, $\\text{fm}$", says: "Masses are in MeV/c², momenta in MeV/c and lengths in femtometres, as in nuclear physics." },
  scales: [{ id: "nuclear", words: { says: "Particles", usual: "$\\text{MeV}$, $\\text{fm}$" }, in: nuclear() }],
};
