// The elements: their names, and what is known of each atom in its ground state. Nothing here is worked out.
//
// Which subshells the electrons are in, and the energy that takes the first of them away, are as listed by the National Institute of Standards
// and Technology: W. C. Martin, A. Musgrove, S. Kotochigova and J. E. Sansonetti, "Ground Levels and Ionization Energies for the Neutral
// Atoms", NIST Standard Reference Database 111, doi:10.18434/T42P4C. That list ends at hassium, 108.

/** The last element of that list. The ones after it are given the regular order here. */
export const LISTED = 108;

const TEXT = `H Hydrogen,He Helium,Li Lithium,Be Beryllium,B Boron,C Carbon,N Nitrogen,O Oxygen,F Fluorine,Ne Neon,Na Sodium,Mg Magnesium,Al Aluminium,
Si Silicon,P Phosphorus,S Sulfur,Cl Chlorine,Ar Argon,K Potassium,Ca Calcium,Sc Scandium,Ti Titanium,V Vanadium,Cr Chromium,Mn Manganese,Fe Iron,
Co Cobalt,Ni Nickel,Cu Copper,Zn Zinc,Ga Gallium,Ge Germanium,As Arsenic,Se Selenium,Br Bromine,Kr Krypton,Rb Rubidium,Sr Strontium,Y Yttrium,
Zr Zirconium,Nb Niobium,Mo Molybdenum,Tc Technetium,Ru Ruthenium,Rh Rhodium,Pd Palladium,Ag Silver,Cd Cadmium,In Indium,Sn Tin,Sb Antimony,
Te Tellurium,I Iodine,Xe Xenon,Cs Caesium,Ba Barium,La Lanthanum,Ce Cerium,Pr Praseodymium,Nd Neodymium,Pm Promethium,Sm Samarium,Eu Europium,
Gd Gadolinium,Tb Terbium,Dy Dysprosium,Ho Holmium,Er Erbium,Tm Thulium,Yb Ytterbium,Lu Lutetium,Hf Hafnium,Ta Tantalum,W Tungsten,Re Rhenium,
Os Osmium,Ir Iridium,Pt Platinum,Au Gold,Hg Mercury,Tl Thallium,Pb Lead,Bi Bismuth,Po Polonium,At Astatine,Rn Radon,Fr Francium,Ra Radium,
Ac Actinium,Th Thorium,Pa Protactinium,U Uranium,Np Neptunium,Pu Plutonium,Am Americium,Cm Curium,Bk Berkelium,Cf Californium,Es Einsteinium,
Fm Fermium,Md Mendelevium,No Nobelium,Lr Lawrencium,Rf Rutherfordium,Db Dubnium,Sg Seaborgium,Bh Bohrium,Hs Hassium,Mt Meitnerium,
Ds Darmstadtium,Rg Roentgenium,Cn Copernicium,Nh Nihonium,Fl Flerovium,Mc Moscovium,Lv Livermorium,Ts Tennessine,Og Oganesson`;
/** `ELEMENTS[z - 1]` is [symbol, name]. */
export const ELEMENTS = TEXT.split(",").map((it) => it.trim().split(" "));

/** First ionisation energies in electronvolts, from hydrogen to hassium. Some of the heaviest are estimates. */
export const IONISATION = [
  13.598, 24.587, 5.392, 9.323, 8.298, 11.26, 14.534, 13.618, 17.423, 21.565, 5.139, 7.646, 5.986, 8.152, 10.487, 10.36, 12.968, 15.76, 4.341, 6.113,
  6.561, 6.828, 6.746, 6.767, 7.434, 7.902, 7.881, 7.64, 7.726, 9.394, 5.999, 7.899, 9.789, 9.752, 11.814, 14, 4.177, 5.695, 6.217, 6.634, 6.759, 7.092,
  7.119, 7.361, 7.459, 8.337, 7.576, 8.994, 5.786, 7.344, 8.608, 9.01, 10.451, 12.13, 3.894, 5.212, 5.577, 5.539, 5.47, 5.525, 5.582, 5.644, 5.67, 6.15,
  5.864, 5.939, 6.022, 6.108, 6.184, 6.254, 5.426, 6.825, 7.55, 7.864, 7.834, 8.438, 8.967, 8.959, 9.226, 10.438, 6.108, 7.417, 7.286, 8.418, 9.318,
  10.749, 4.073, 5.278, 5.38, 6.307, 5.89, 6.194, 6.266, 6.026, 5.974, 5.992, 6.198, 6.282, 6.368, 6.5, 6.58, 6.626, 4.96, 6.02, 6.8, 7.8, 7.7, 7.6,
];

export const LETTERS = "spdf";
/** A subshell: `n`, `l`, its name, and how many states it has: 2l + 1 shapes, with two spins each. */
const subshell = (n, l) => Object.freeze({ n, l, key: `${n}${LETTERS[l]}`, room: 2 * (2 * l + 1) });
/** The regular order: by n + l, and by n where that is the same. */
export const REGULAR = Array.from({ length: 8 }, (_, n) => Array.from({ length: Math.min(n + 1, 4) }, (_, l) => subshell(n + 1, l))).flat()
  .sort((a, b) => a.n + a.l - b.n - b.l || a.n - b.n);
export const SHELLS = Object.freeze(Object.fromEntries(REGULAR.map((it) => [it.key, it])));

// Where a ground state departs from the regular order: the subshells that hold another number than it gives.
const EXCEPTIONS = {
  24: "3d5 4s1", 29: "3d10 4s1", 41: "4d4 5s1", 42: "4d5 5s1", 44: "4d7 5s1", 45: "4d8 5s1", 46: "4d10 5s0", 47: "4d10 5s1",
  57: "4f0 5d1", 58: "4f1 5d1", 64: "4f7 5d1", 78: "5d9 6s1", 79: "5d10 6s1",
  89: "5f0 6d1", 90: "5f0 6d2", 91: "5f2 6d1", 92: "5f3 6d1", 93: "5f4 6d1", 96: "5f7 6d1", 103: "6d0 7p1",
};
export const irregular = (z) => Object.hasOwn(EXCEPTIONS, z);

/** Puts `z` electrons into subshells one after the other: { "1s": 2, … }. */
export function pour(z, order = REGULAR) {
  const out = {};
  for (const { key, room } of order) {
    if (z <= 0) break;
    out[key] = Math.min(z, room);
    z -= out[key];
  }
  return out;
}
/** The ground state of element `z`: how many electrons are in each subshell, as listed. */
export function ground(z) {
  const out = pour(z);
  for (const it of EXCEPTIONS[z]?.split(" ") ?? []) {
    out[it.slice(0, 2)] = Number(it.slice(2));
    if (!out[it.slice(0, 2)]) delete out[it.slice(0, 2)];
  }
  return out;
}
