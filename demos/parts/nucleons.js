// Protons and neutrons as three quarks: which lines run where in four things that happen to them, and the numbers that go with each. No diagram gives how three quarks hold together, so
// what that does to a number is measured: the strength g_A, the magnetic moments, and how the charge is spread. Nothing here draws.

import { ALPHA, CKM, GF, particle } from "./standard-model.js";

const { PI, cos, exp, hypot, max, sin, sqrt } = Math;
const HBAR = 6.582119569e-22; // MeV s
const HC = 197.3269804; // MeV fm
const ME = particle("e").mass * 1e3;
const G = GF * 1e-6; // MeV⁻²
const UD = hypot(...CKM.ud);

/** Masses in MeV, moments in units of eħ/2m_p, the axial strength, the neutron's life in s with its error, the proton's radius in fm (Particle Data Group and CODATA). */
export const PROTON = 938.27209;
export const GAP = 1.29333;
export const AXIAL = 1.2753;
export const MOMENTS = Object.freeze({ p: 2.792847, n: -1.913043 });
export const LIFE = [878.4, 0.5];
export const RADIUS = 0.841;
export const PION = 139.5704;

// --- a neutron falls apart ------------------------------------------------------------------------------------------------------
/** What light sent out and taken back adds to the rate, as worked out by Czarnecki, Marciano and Sirlin (2019), and the part of it that a caught neutrino shares. */
const LOOPS = 1.03947;
const INNER = 1.02467;
/** By how much the proton's charge pulls the electron back, at a total energy E. */
const pull = (E, p) => {
  const x = (2 * PI * ALPHA * E) / p;
  return x / (1 - exp(-x));
};
/** How the electron shares the energy: dΓ/dT in 1/(s MeV) at a kinetic energy T, for a neutron heavier than a proton by `gap`. */
export function betaAt(T, gap = GAP, axial = AXIAL) {
  const E = T + ME;
  const left = gap - E;
  if (T <= 0 || left <= 0) return 0;
  const p = sqrt(E * E - ME * ME);
  return ((G * UD) ** 2 * (1 + 3 * axial * axial) * LOOPS * pull(E, p) * p * E * left * left) / (2 * PI ** 3) / HBAR;
}
/** Decays in a second. The mean life is one over it. */
export function betaRate(gap = GAP, axial = AXIAL) {
  const top = gap - ME;
  if (top <= 0) return 0;
  // In u with T = top u², which is smooth at the lower end: Simpson's rule.
  const n = 200;
  const f = (u) => betaAt(top * u * u, gap, axial) * 2 * top * u;
  let sum = 0;
  for (let i = 1; i < n; i++) sum += (i % 2 ? 4 : 2) * f(i / n);
  return sum / (3 * n);
}

// --- a proton catches an antineutrino -------------------------------------------------------------------------------------------
/** The least energy that does it, in MeV. */
export const CATCH = ((PROTON + GAP + ME) ** 2 - PROTON ** 2) / (2 * PROTON);
/** The area that a proton shows an antineutrino of E MeV, in cm². The last factor is the recoil, to first order (Vogel and Beacom, 1999). */
export function caught(E, axial = AXIAL) {
  const out = E - GAP;
  if (E < CATCH || out <= ME) return 0;
  return (((G * UD) ** 2 * (1 + 3 * axial * axial) * INNER * out * sqrt(out * out - ME * ME)) / PI) * (HC * 1e-13) ** 2 * (1 - (7 * E) / PROTON);
}
/** Antineutrinos from uranium-235 for each fission and MeV (Huber and Schwetz, 2004, to second order), good from 2 to 8 MeV. */
export const reactor = (E) => exp(0.904 - 0.184 * E - 0.0878 * E * E);

// --- an electron meets a nucleon ------------------------------------------------------------------------------------------------
/** What E GeV of electron gives at an angle: the photon's Q² in GeV², and the share of its energy that the electron keeps. */
export function passed(E, theta) {
  const keeps = 1 / (1 + ((E * 1e3) / PROTON) * (1 - cos(theta)));
  return { keeps, Q2: 2 * E * E * keeps * (1 - cos(theta)) };
}
/** How much of the charge and of the magnetism answers a photon of Q²: Hofstadter's dipole, and for the neutron's charge Galster's shape. */
export function forms(Q2, who) {
  const dipole = (1 + Q2 / 0.71) ** -2;
  const tau = Q2 / (4 * (PROTON * 1e-3) ** 2);
  if (who === "point") return { charge: 1, magnet: 1, tau };
  return { charge: who === "p" ? dipole : (-MOMENTS.n * tau * dipole) / (1 + 5.6 * tau), magnet: MOMENTS[who] * dipole, tau };
}
/** dσ/dΩ in barn for an electron of E GeV on a nucleon at rest: Rosenbluth's formula. */
export function thrown(E, theta, who = "p") {
  const { keeps, Q2 } = passed(E, theta);
  const { charge, magnet, tau } = forms(Q2, who);
  const [s, c] = [sin(theta / 2) ** 2, cos(theta / 2) ** 2];
  const mott = ((ALPHA * HC * 1e-3) ** 2 / (4 * E * E * s * s)) * keeps * 0.01; // fm² to barn
  return mott * (((charge ** 2 + tau * magnet ** 2) / (1 + tau)) * c + 2 * tau * magnet ** 2 * s);
}
/** How finely such a photon sees, ħ/Q in fm. */
export const grain = (Q2) => (HC * 1e-3) / sqrt(max(Q2, 1e-12));

// --- two of them pull on each other ---------------------------------------------------------------------------------------------
/** How far something of m MeV reaches when it is passed across: ħ/mc in fm. That was Yukawa's thought of 1935. */
export const reach = (m) => HC / m;
/** What is left at r fm of the pull that a carrier without mass would have. */
export const left = (r, m) => exp(-r / reach(m));

// --- which line runs where ------------------------------------------------------------------------------------------------------
const FLAT = [0.62, 0.74, 0.86];
/** Quarks that nothing happens to, from side to side. */
const by = (codes, ys) => codes.map((code, i) => ({ code, path: [[0, ys[i]], [1, ys[i]]], ends: [code, code] }));
const HIT = 0.47;
/**
 * The pictures. Each has `lines` with a `path` of [x, y] from 0 to 1, time running to the right, and `ends` with the names at both sides; `spots` where lines meet; `groups`, the
 * nucleons, as [name, side, top, bottom]; and `holds`, places between two quarks where gluons are drawn.
 */
export function quarkLines(event, { struck = 1, target = "p" } = {}) {
  const holds = [[0.1, 0], [0.24, 1], [0.76, 1], [0.9, 0]].map(([x, i]) => [x, FLAT[i], FLAT[i + 1]]);
  const groups = (a, b) => [[a, 0, FLAT[0], FLAT[2]], [b, 1, FLAT[0], FLAT[2]]];
  if (event === "beta") {
    const [turn, meet] = [[0.36, FLAT[0]], [0.6, 0.33]];
    return {
      lines: [
        { code: "d", path: [[0, FLAT[0]], turn], ends: ["d", null] }, { code: "u", path: [turn, [1, FLAT[0]]], ends: [null, "u"] }, ...by(["u", "d"], FLAT.slice(1)),
        { code: "W-", path: [turn, meet], name: "W⁻" }, { code: "e", path: [meet, [1, 0.12]], ends: [null, "e"] }, { code: "ve~", path: [meet, [1, 0.38]], ends: [null, "ve~"] },
      ], spots: [turn, meet], groups: groups("n", "p"), holds,
    };
  }
  if (event === "catch") {
    const [turn, meet] = [[HIT, FLAT[0]], [HIT, 0.26]];
    return {
      lines: [
        { code: "u", path: [[0, FLAT[0]], turn], ends: ["u", null] }, { code: "d", path: [turn, [1, FLAT[0]]], ends: [null, "d"] }, ...by(["u", "d"], FLAT.slice(1)),
        { code: "ve~", path: [[0, 0.12], meet], ends: ["ve~", null] }, { code: "e~", path: [meet, [1, 0.12]], ends: [null, "e~"] }, { code: "W+", path: [turn, meet], name: "W" },
      ], spots: [turn, meet], groups: groups("p", "n"), holds,
    };
  }
  if (event === "hit") {
    const codes = target === "p" ? ["u", "u", "d"] : ["u", "d", "d"];
    const [spot, meet] = [[HIT, FLAT[struck - 1]], [HIT, 0.24]];
    return {
      lines: [...by(codes, FLAT), { code: "e", path: [[0, 0.12], meet], ends: ["e", null] }, { code: "e", path: [meet, [1, 0.12]], ends: [null, "e"] }, { code: "A", path: [meet, spot], name: "γ" }],
      spots: [spot, meet], groups: groups(target, target), holds,
    };
  }
  const [top, low] = [[0.08, 0.18, 0.28], [0.72, 0.82, 0.92]];
  return {
    lines: [
      ...by(["u", "d"], top.slice(0, 2)), ...by(["u", "d"], low.slice(1)),
      { code: "u", path: [[0, top[2]], [0.34, top[2]], [0.45, 0.38], [0.45, 0.6], [0.58, low[0]], [1, low[0]]], ends: ["u", "u"] },
      { code: "d", path: [[0, low[0]], [0.42, low[0]], [0.55, 0.6], [0.55, 0.38], [0.66, top[2]], [1, top[2]]], ends: ["d", "d"] },
    ],
    spots: [], groups: [["p", 0, top[0], top[2]], ["n", 1, top[0], top[2]], ["n", 0, low[0], low[2]], ["p", 1, low[0], low[2]]], pair: ["π⁺", 0.5, 0.5],
    holds: [[0.1, top[0], top[1]], [0.22, top[1], top[2]], [0.88, top[0], top[1]], [0.78, top[1], top[2]], [0.1, low[1], low[2]], [0.22, low[0], low[1]], [0.88, low[1], low[2]], [0.78, low[0], low[1]]],
  };
}
/** The charges of a nucleon's quarks, in the order of the picture. A photon meets each of them, and the three arrows add up. */
export const quarksOf = (who) => (who === "p" ? ["u", "u", "d"] : ["u", "d", "d"]);
/** The four things that happen. */
export const EVENTS = Object.freeze([["beta", "A neutron falls apart"], ["catch", "A proton catches an antineutrino"], ["hit", "An electron looks inside"], ["pion", "Two of them hold on"]]);
/** Where the curve of a decay is highest. */
export const peakOf = (f, from, to, n = 400) => {
  let best = [from, 0];
  for (let i = 0; i <= n; i++) {
    const x = from + ((to - from) * i) / n;
    if (f(x) > best[1]) best = [x, f(x)];
  }
  return best;
};
export const waterLightYears = (area) => (area ? 1 / (6.69e22 * area) / 9.4607e17 : Infinity);
