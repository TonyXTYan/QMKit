// What the numbers of a lab with ħ = m = 1 stand for once somebody says which particle it is and what a length of 1 is: `units` for such a lab, which kit/units.js explains.
// All factors come from the library's own units.convert.

import { qm } from "../kit/qm.js";

const { convert, scaled, ATOMIC } = qm.units;
const [ELECTRON, ATOMIC_MASS] = ["m_e", "u"].map((unit) => convert(1, "mass", unit, "kg"));

/** A particle of mass `m` in kg, with `length` in metres as 1. Energies are "eV", or "K" for atoms, whose energies are read as temperatures. */
export function particle(id, says, usual, { m, length, energy = "eV" }) {
  const own = scaled({ m, length });
  const to = (quantity, unit, name = unit, more = {}) => ({ by: convert(1, quantity, own, unit), unit: name, ...more });
  const si = {
    length: to("length", "m", "m", { prefixes: true }),
    time: to("time", "s", "s", { prefixes: true }),
    energy: to("energy", "J", "J", { prefixes: true }),
  };
  return {
    id, words: { says, usual },
    in: {
      usual: { ...si, energy: energy === "K" ? to("temperature", "K", "K", { prefixes: true, after: " $\\times\\,k_\\mathrm{B}$" }) : to("energy", "eV", "eV", { prefixes: true }) },
      si,
      atomic: { length: to("length", ATOMIC, "$a_0$"), time: to("time", ATOMIC, "$\\hbar/E_\\mathrm{h}$"), energy: to("energy", ATOMIC, "$E_\\mathrm{h}$") },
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
    particle("helium", "1 µm, for a helium-4 atom", "$\\text{µm}$, $\\text{µK}$", { m: 4.002602 * ATOMIC_MASS, length: 1e-6, energy: "K" }),
    particle("rubidium", "1 µm, for a rubidium-87 atom", "$\\text{µm}$, $\\text{nK}$", { m: 86.90918 * ATOMIC_MASS, length: 1e-6, energy: "K" }),
  ],
};
/** For a lab that only an electron makes sense in. */
export const ELECTRONS = { id: "electrons", own: { ...own, says: "$\\hbar$ and the electron's mass are 1." }, label: "A length of 1 is", scales: [electron("electron", "1 nm", 1e-9), electron("electron-10", "10 nm", 1e-8)] };
