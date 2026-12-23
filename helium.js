// Metastable helium and light near 1083 nm: masses, and the lines from 2³S₁ to 2³P, for turning a laser into a lattice.

import * as qm from "./qmkit.js?v=a605257e84";

const { h: H, hbar: HBAR, c: LIGHT } = qm.units.SI;
const UNIT = 1.66053906892e-27; // kg, CODATA 2022
export const D0 = 276764.0947; // GHz: 2³S₁ → 2³P₀ of helium-4, which laser frequencies are counted from
export const GAMMA = 1.0216e7; // 1/s, how fast 2³P decays
const SATURATION = (H * LIGHT * GAMMA * Math.PI) / (3 * (LIGHT / (1e9 * D0)) ** 3); // W/m², of the closed transition: 0.167 mW/cm²

/**
 * Lines as [GHz from D0, share of the whole strength]. Helium-4: centroid from arXiv:1201.1362, splittings 29,616.95 and 2,291.18 MHz.
 * Helium-3: from 2³S₁, F = 3/2, the state that is trapped; frequencies from arXiv:1201.1362, strengths from arXiv:physics/0203040, table 9.
 */
export const atoms = {
  he4: { name: "helium-4", mass: 4.002603254 * UNIT, lines: [["D0", 0, 1 / 9], ["D1", -29.61695, 3 / 9], ["D2", -31.90813, 5 / 9]] },
  he3: {
    name: "helium-3", mass: 3.016029322 * UNIT,
    lines: [["C9", -31.0975, 0.09371], ["C7", -58.5224, 0.00892], ["C6", -59.1904, 0.07296], ["C5", -63.7026, 0.32442], ["C3", -65.4835, 0.5]],
  },
};
/**
 * What the lines of helium-4 weigh for one spin state and linearly polarised light: squares of Clebsch-Gordan coefficients, D0, D1, D2.
 * Helium-3 always takes the mean over its spin states.
 */
export const spins = {
  mean: [1 / 9, 3 / 9, 5 / 9],
  zeroAlong: [1 / 3, 0, 2 / 3],
  zeroAcross: [0, 1 / 2, 1 / 2],
  oneAlong: [0, 1 / 2, 1 / 2],
  oneAcross: [1 / 6, 1 / 4, 7 / 12],
};

/** Two beams that cross at `angle` degrees: the lattice's k in 1/m, and for this atom the recoil in m/s and ω_r in 1/s. */
export function lattice(atom, { angle, laser = 0 }) {
  const k = ((2 * Math.PI * 1e9 * (D0 + laser)) / LIGHT) * Math.sin((angle * Math.PI) / 360);
  const recoil = (HBAR * k) / atoms[atom].mass;
  return { k, recoil, rate: (k * recoil) / 2 };
}

/**
 * What two equal beams do to an atom at their centre: `power` in mW each, `waist` in mm (1/e² radius), `laser` in GHz from D0.
 *   rabi     the two-photon Rabi frequency Ω₁Ω₂/2Δ summed over the lines, in rad/s, negative for a net red detuning
 *   scatter  photons a second scattered while the light is at its peak
 *   near     the closest line, as [name, GHz away]
 */
export function light(atom, { power, waist, laser, spin = "mean" }) {
  const intensity = (2e-3 * power) / (Math.PI * (1e-3 * waist) ** 2);
  const single = (GAMMA * GAMMA * intensity) / (2 * SATURATION); // Ω₁² of a line that had all of the strength
  let [rabi, scatter, near] = [0, 0, [null, Infinity]];
  atoms[atom].lines.forEach(([name, at, mean], i) => {
    const share = atom === "he4" ? spins[spin][i] : mean;
    const away = laser - at;
    if (share === 0) return;
    if (Math.abs(away) < Math.abs(near[1])) near = [name, away];
    const delta = 2 * Math.PI * 1e9 * (Math.abs(away) < 1e-6 ? 1e-6 : away);
    rabi += (share * single) / (2 * delta);
    scatter += (GAMMA * share * single) / (2 * delta * delta); // both beams together, far from saturation
  });
  return { intensity, rabi, scatter, near };
}
