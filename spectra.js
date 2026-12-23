// The lines that atoms draw in light: where they are, and how strongly a star of a given temperature shows them. No drawing.
//
// Wavelengths (in air), oscillator strengths and energies are those of the NIST Atomic Spectra Database, read in December 2026
// (Kramida, Ralchenko, Reader and the NIST ASD Team, https://physics.nist.gov/asd), and so are the ionisation energies. The lines of
// hydrogen, and of helium with one electron left, are worked out from QMKit's own hydrogen atom instead.
//
// A star here is a glowing surface behind one layer of gas, the "reversing layer" of the 1920s. Boltzmann's law says how many atoms wait
// on the level that a line starts from, and Saha's how many have lost an electron. This is how Cecilia Payne explained the spectra of
// the stars in her book Stellar Atmospheres (1925): much the same mixture everywhere, at different temperatures.

import { hydrogen } from "./qmkit.js?v=a605257e84";
import { atomicUnits } from "./sim.js?v=a605257e84";

const { exp, log10, max, min } = Math;
const K = 8.617333262e-5; // Boltzmann's constant, eV per kelvin
const CM = 1.239841984e-4; // eV per cm⁻¹

/** What the game shows of the spectrum, in nm. */
export const RANGE = [378, 712];

/**
 * The elements: atoms for every 10¹² of hydrogen, as a logarithm; the energies in eV that take away the first electron and the second;
 * and how many states the lowest term of the atom has, then of the ion, then of what is left after that.
 * Atoms: Asplund, Amarsi and Grevesse, A&A 653, A141 (2021), for the Sun's surface; mercury from meteorites.
 */
export const ELEMENTS = {
  H: { name: "Hydrogen", atoms: 12, ions: [13.5984], states: [2, 1] },
  He: { name: "Helium", atoms: 10.914, ions: [24.5874, 54.4178], states: [1, 2, 1] },
  Li: { name: "Lithium", atoms: 0.96, ions: [5.3917, 75.6401], states: [2, 1, 2] },
  Ne: { name: "Neon", atoms: 8.06, ions: [21.5645, 40.963], states: [1, 6, 9] },
  Na: { name: "Sodium", atoms: 6.22, ions: [5.1391, 47.2864], states: [2, 1, 6] },
  Mg: { name: "Magnesium", atoms: 7.55, ions: [7.6462, 15.0353], states: [1, 2, 1] },
  Ca: { name: "Calcium", atoms: 6.3, ions: [6.1132, 11.8717], states: [1, 2, 1] },
  Fe: { name: "Iron", atoms: 7.46, ions: [7.9025, 16.1992], states: [25, 30, 25] },
  Hg: { name: "Mercury", atoms: 1.17, ions: [10.4375, 18.7569], states: [1, 2, 1] },
};

/** NIST: wavelength in air (nm), log gf, and the energy of the lower level (cm⁻¹). Parts of one line that come from close levels are all listed. */
const NIST = {
  He: [[388.865, -1.191, 159856], [388.865, -0.969, 159856], [402.619, -0.705, 169087], [402.619, -0.976, 169087], [447.148, -1.036, 169087],
    [447.148, -0.287, 169087], [447.148, -1.036, 169087], [447.148, -0.558, 169087], [492.193, -0.443, 171135], [501.568, -0.82, 166277],
    [587.562, -0.34, 169087], [587.562, 0.409, 169087], [587.562, -0.339, 169087], [587.562, 0.138, 169087], [667.815, 0.329, 171135],
    [706.519, -0.459, 169087], [706.519, -0.681, 169087]],
  Li: [[460.283, -0.609, 14904], [460.289, -0.354, 14904], [610.354, 0.106, 14904], [610.365, -0.593, 14904], [670.776, -0.002, 0], [670.791, -0.303, 0]],
  Ne: [[585.249, -0.5, 135889], [588.189, -0.75, 134042], [594.483, -0.52, 134042], [607.434, -0.48, 134459], [609.616, -0.3, 134459],
    [614.306, -0.1, 134042], [616.359, -0.6, 134819], [626.65, -0.36, 134819], [633.443, -0.31, 134042], [638.299, -0.23, 134459],
    [640.225, 0.346, 134042], [650.653, -0.02, 134459], [659.895, -0.34, 135889], [667.828, -0.11, 135889], [692.947, -0.2, 135889], [703.241, -0.228, 134042]],
  Na: [[588.995, 0.108, 0], [589.592, -0.194, 0]],
  Mg: [[382.935, -0.227, 21850], [383.23, -0.353, 21870], [383.23, 0.125, 21870], [383.829, 0.397, 21911], [383.829, -0.351, 21911],
    [516.732, -0.87, 21850], [517.268, -0.393, 21870], [518.36, -0.167, 21911]],
  Ca: [[422.673, 0.244, 0], [442.544, -0.358, 15158], [443.496, -0.01, 15210], [443.569, -0.519, 15210], [445.478, 0.26, 15316], [445.589, -0.53, 15316],
    [558.876, 0.21, 20371], [559.447, -0.05, 20349], [559.849, -0.22, 20335], [612.222, -0.315, 15210], [616.217, -0.089, 15316],
    [643.907, 0.47, 20371], [646.257, 0.31, 20349], [649.378, 0.14, 20335]],
  "Ca+": [[393.366, 0.135, 0], [396.847, -0.18, 0]],
  Fe: [[382.042, 0.119, 6928], [385.991, -0.71, 0], [404.581, 0.28, 11976], [406.359, 0.062, 12561], [407.174, -0.022, 12969], [427.176, -0.164, 11976],
    [430.79, -0.072, 12561], [432.576, 0.006, 12969], [438.354, 0.2, 11976], [440.475, -0.142, 12561], [516.749, -1.118, 11976],
    [526.954, -1.321, 6928], [527.036, -1.339, 12969], [532.804, -1.466, 7377]],
  Hg: [[404.656, -0.82, 37645], [435.834, -0.32, 39412], [546.075, -0.19, 44043], [576.961, -0.23, 54069], [579.067, -0.11, 54069]],
};
/** Hydrogen's lines as NIST has them, in air, to compare: levels 3 to 9 down to 2, and helium's from 4 to 3 with one electron left. */
export const MEASURED = { H: { 3: 656.279, 4: 486.135, 5: 434.0462, 6: 410.174, 7: 397.0072, 8: 388.9049, 9: 383.5384 }, "He+": { 4: 468.57 } };

/** A wavelength in air from the one in empty space, both in nm: Peck and Reeder, J. Opt. Soc. Am. 62, 958 (1972), as NIST does it. */
export function inAir(nm) {
  const s = (1000 / nm) ** 2;
  return nm / (1 + 1e-8 * (8060.51 + 2480990 / (132.274 - s) + 17455.7 / (39.32957 - s)));
}

/** An atom with one electron: a nucleus of charge Z and `heavy` times the electron's mass. Energies in eV. */
export function oneElectron(Z, heavy) {
  const { energy, hc } = atomicUnits();
  const atom = hydrogen({ Z, m: 1 / (1 + 1 / heavy) });
  const level = (n) => atom.energy(n) * energy;
  return {
    level,
    /** The line between two levels, for all the states of each together. */
    line(n, up) {
      const gap = level(up) - level(n);
      let gf = 0;
      for (let l = 0; l < n; l++) for (const k of [l - 1, l + 1]) if (k >= 0) gf += (4 / 3) * (gap / energy) * max(l, k) * atom.rMatrix(n, l, up, k) ** 2;
      return { nm: inAir(hc / gap), gf, low: level(n) - level(1) };
    },
  };
}
const HYDROGEN = oneElectron(1, 1836.152673);
const HELIUM = oneElectron(2, 7294.299541);
export const hydrogenLine = (up) => HYDROGEN.line(2, up);
export const hydrogenLevel = HYDROGEN.level;

/** Parts of a line closer together than this, in nm, are one line. */
const CLOSE = 0.3;
function merge(parts) {
  const lines = [];
  for (const [nm, lg, low] of parts) {
    const gf = 10 ** lg;
    const last = lines.at(-1);
    if (last && nm - last.nm < CLOSE) {
      last.nm = (last.nm * last.gf + nm * gf) / (last.gf + gf);
      last.gf += gf;
    } else lines.push({ nm, gf, low: low * CM });
  }
  return lines;
}
const nist = (key) => merge(NIST[key]);
const kind = (key, lines, more = []) => {
  const element = key.replace("+", "");
  const ion = key.endsWith("+") ? 1 : 0;
  return { key, element, ion, name: ELEMENTS[element].name + (ion ? "⁺" : ""), symbol: element + (ion ? "⁺" : ""), lines, more };
};
/**
 * Whose lines there are. `lines` is the fingerprint: the ones that show together. `more` are hydrogen's next ones, which only strong lines
 * bring with them. A "+" has lost an electron, and with it goes one pattern and comes another.
 */
export const KINDS = Object.fromEntries([
  kind("H", [6, 5, 4, 3].map(hydrogenLine), [9, 8, 7].map(hydrogenLine)),
  kind("He", nist("He")),
  kind("He+", [[4, 9], [3, 4], [4, 7], [4, 6]].map(([n, up]) => HELIUM.line(n, up))),
  ...["Li", "Ne", "Na", "Mg", "Ca", "Ca+", "Fe", "Hg"].map((key) => kind(key, nist(key))),
].map((it) => [it.key, it]));

// --- a star -------------------------------------------------------------------------------------------------------------------------
/** The layer: the pressure of its free electrons in pascals, its hydrogen in atoms per square metre, and the speed of its gas in m/s. */
export const LAYER = { pressure: 10, column: 1e28, speed: 2000 };

/** Which share of an element's atoms has lost no electron, one, or two, by Saha's equation. */
export function ionised(element, kelvin, pressure = LAYER.pressure) {
  const { ions, states } = ELEMENTS[element];
  // (2πm/h²)^{3/2} (kT)^{5/2} in pascals is 0.0333 T^{5/2}, and a free electron has two states of spin.
  const shares = [1];
  ions.forEach((eV, i) => shares.push(shares[i] * ((0.03333 * kelvin ** 2.5 * 2 * states[i + 1]) / (states[i] * pressure)) * exp(-eV / (K * kelvin))));
  const all = shares.reduce((a, b) => a + b);
  return shares.map((s) => s / all);
}
/** The share of the hydrogen atoms, those that have lost their electron included, that is on level 2, where the visible lines start. */
export const ready = (kelvin) => ionised("H", kelvin)[0] * 4 * exp(-(hydrogenLevel(2) - hydrogenLevel(1)) / (K * kelvin));

/** How thick the layer is for the middle of a line, as a power of ten: at 0 it lets a share 1/e through. */
export function thickness({ element, ion }, { nm, gf, low }, kelvin) {
  const { atoms, states } = ELEMENTS[element];
  const waiting = (ionised(element, kelvin)[ion] * gf * exp(-low / (K * kelvin))) / states[ion];
  return log10(max((1.497e-6 * LAYER.column * 10 ** (atoms - 12) * waiting * nm * 1e-9) / LAYER.speed, 1e-99));
}
/** Lines thinner than this take less than about 0.01 nm out of the light, and are left out. */
export const FAINT = 2;
/** How dark a line is drawn, from its thickness: 0 if it is left out, and otherwise from 0.4 to 1, so that every line there is can be seen. */
export const darkness = (thick) => (thick < FAINT ? 0 : 0.4 + 0.6 * min((thick - FAINT) / 3, 1));

/** The dark lines of a star, and for each kind whether its fingerprint is there: "all" of it, "some", or "none". */
export function star(kelvin) {
  const lines = [];
  const shows = {};
  for (const kind of Object.values(KINDS)) {
    const seen = (line) => {
      const dark = darkness(thickness(kind, line, kelvin));
      if (dark) lines.push({ nm: line.nm, dark, key: kind.key });
      return dark > 0;
    };
    const n = kind.lines.filter(seen).length;
    kind.more.forEach(seen);
    shows[kind.key] = n === kind.lines.length ? "all" : n ? "some" : "none";
  }
  return { lines: lines.sort((a, b) => a.nm - b.nm), shows };
}
/** How far, in nm, the loneliest line of a kind's fingerprint is from every line of a spectrum. */
export const apart = (key, lines) => max(...KINDS[key].lines.map(({ nm }) => min(...lines.map((it) => Math.abs(it.nm - nm)))));

/**
 * The classes of stars, hottest first: temperatures to draw from (K), a middle one, and well-known members, from Fraknoi, Morrison and
 * Wolff, Astronomy 2e, section 17.3 (OpenStax). Class M is not here, because its light is full of the bands of molecules.
 */
export const CLASSES = {
  O: { range: [33000, 40000], round: 500, stars: ["10 Lacertae"] },
  B: { range: [13500, 22000], round: 500, stars: ["Rigel", "Spica"] },
  A: { range: [8000, 9900], round: 100, stars: ["Sirius", "Vega"] },
  F: { range: [6100, 7300], round: 100, stars: ["Canopus", "Procyon"] },
  G: { range: [5500, 5900], round: 100, stars: ["the Sun", "Capella"] },
  K: { range: [4200, 5100], round: 100, stars: ["Arcturus", "Aldebaran"] },
};

// --- colours ------------------------------------------------------------------------------------------------------------------------
const bell = (v, at, left, right) => exp(-0.5 * ((v - at) / (v < at ? left : right)) ** 2);
/** What the eye makes of one wavelength: the fit of Wyman, Sloan and Shirley to the CIE curves, JCGT 2 (2), 1 (2013). */
const eye = (nm) => [
  1.056 * bell(nm, 599.8, 37.9, 31) + 0.362 * bell(nm, 442, 16, 26.7) - 0.065 * bell(nm, 501.1, 20.4, 26.2),
  0.821 * bell(nm, 568.8, 46.9, 40.5) + 0.286 * bell(nm, 530.9, 16.3, 31.1),
  1.217 * bell(nm, 437, 11.8, 36) + 0.681 * bell(nm, 459, 26, 13.8),
];
const screen = ([x, y, z]) => [3.2406 * x - 1.5372 * y - 0.4986 * z, -0.9689 * x + 1.8758 * y + 0.0415 * z, 0.0557 * x - 0.204 * y + 1.057 * z];
const bright = ([r, g, b]) => 0.2126 * r + 0.7152 * g + 0.0722 * b;
/**
 * The colour of a wavelength on a screen, as linear-light RGB. Brightness is evened out, so that a line shows as well in the violet as in
 * the green, which is far from how the eye sees them, with yellow a little brighter, or it would be olive. White is mixed in where a
 * screen has no such colour. Beyond the ends given here the hue hardly changes for the eye.
 */
export function light(nm) {
  const level = 0.2 + 0.28 * bell(nm, 576, 32, 24);
  let c = screen(eye(min(max(nm, 430), 660)));
  const under = min(...c, 0);
  c = c.map((v) => v - under);
  const k = level / bright(c);
  c = c.map((v) => v * k);
  const over = max(...c);
  return over > 1 ? c.map((v) => level + ((v - level) * (1 - level)) / (over - level)) : c;
}
/** The colour of something that glows at a temperature, as bright as a screen can show it. */
export function glowing(kelvin) {
  const sum = [0, 0, 0];
  for (let nm = 380; nm <= 720; nm += 10) {
    const power = 1 / (nm ** 5 * (exp(1.438777e7 / (nm * kelvin)) - 1));
    eye(nm).forEach((v, i) => (sum[i] += v * power));
  }
  const c = screen(sum).map((v) => max(v, 0));
  return c.map((v) => v / max(...c));
}
